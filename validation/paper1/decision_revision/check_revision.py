"""Read-only regression tests for the new calculations. Run with Python 3.10+."""
import csv
import json
import math
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def check_taiwan():
    """History: the first run with 199 resamples. The paper prints the 999-resample run (verify_taiwan_numbers.py)."""
    f = ROOT / "ceiling_suite/p1_empirics/results/p1_dev_robustness_1212.json"
    d = json.loads(f.read_text())["ratio_runs"]["baseline"]
    for model, targets in [("common", [216, 161, 300, 154, 288]), ("class", [87, 65, 119, 63, 113])]:
        row = d["point"][model]["NOFB"]
        ratio = row["tags"] / row["price"]
        assert math.isclose(ratio, row["ratio"], rel_tol=1e-10)
        items = [ratio]
        for block in (20, 60):
            b = d[f"bootstrap_block{block}"][model]["rates"]["NOFB"]["ratio"]
            assert b["draws"] == 199 and math.isclose(b["est"], ratio)
            items.extend(b["ci95"])
        assert list(map(round, items)) == targets
        print(model, "shared no-feedback alternative, 20- and 60-day intervals", items)


def check_fees():
    # Two groups in increasing memory order. The halt removes the second group.
    # The losses are computed without any imported results from the manuscript.
    delta = 0.05
    r = delta / math.sqrt(3)
    groups = [(.05 / (.5+r), .05 / (.5-r)), (.025 / (.5+delta), .075 / (.5-delta/3))]
    ll, hh = groups[1]
    assert round((ll+hh-.075)/hh, 4) == .8096
    assert round((ll+hh)*2/(3*hh), 4) == .8620
    for cost in (1., .4):
        loss = []
        for low, high in groups:
            assert .3 + (low+high)/3 <= .375
            loss.append(((low+cost*high)*2/3, cost*high + .1*(.3+low > .375)))
        b, c = loss[0][1]-loss[0][0], loss[1][0]-loss[1][1]
        if cost == 1:
            assert b > 0 and c < 0
            continue
        assert b > 0 and c > 0

        def risk(d):
            z = math.log(b/c)/d
            return (b*math.erfc((z+d/2)/math.sqrt(2)) + c*math.erfc((d/2-z)/math.sqrt(2)))/4

        # The rounded response distance suffices at the printed precision.
        price, tags = (risk(math.sqrt(2)*d) for d in (.00231, 2.5))
        assert .002 < price-tags < .005
        assert round(price-tags, 6) == .004017
        print("price regret, verified regret and fee threshold", price, tags, price-tags)


def check_counts():
    rows = (HERE / "paired.txt").read_text().splitlines()
    assert len(rows) == 12
    for offset, want in enumerate([[0,299,398], [0,265,109,454,397,282,0,131,26],
                                   [0,34,289,346,272,299,0,0,193]]):
        body = [re.findall(r"\[([ 0-9]+)\]", row) for row in rows[offset::3]]
        nums = [list(map(int, " ".join(v).split())) for v in body]
        assert [sum(x) for x in zip(*nums, strict=True)] == want
    with (HERE / "finite_grid.csv").open() as f:
        grid = list(csv.DictReader(f))
    assert len({tuple(list(x.values())[:4]) for x in grid}) == len(grid) == 36
    values = [float(x["finite KL"])/(int(x["n"])*float(x["limiting KL rate"])) for x in grid]
    assert math.isclose(min(values), .99207763, abs_tol=1e-7)
    assert math.isclose(max(values), .99967885, abs_tol=1e-7)
    print("finite-record ratio range", min(values), max(values))


def check_guards():
    # Check equality, near-fold and wrong-branch cases. These are regression
    # examples of the deterministic implications, not distributional proofs.
    for m in (1., .01, 1e-5):
        for e in (0., .001*m):
            for tau in (0., .002*m):
                root = .65
                trial = root + (e+tau)/m
                assert abs(m*(trial-root)-e) <= tau+1e-14
                assert abs(trial-root) <= (e+tau)/m+1e-14
    f = lambda x: (x-.3)*(.6-x)*(.8-x)
    assert f(.29) < 0 < f(.31) and f(.7) < 0  # false principal bracket
    for xi in (1e-6, .1, 1.):
        for sign in (-1, 1):
            for perturbation in (-2., 0., 2.):
                observed = sign*6*xi
                truth = observed - perturbation*xi
                assert abs(truth) >= 4*xi - 1e-14
    print("root and determinant boundary cases passed")


if __name__ == "__main__":
    check_fees()
    check_counts()
    check_guards()
    check_taiwan()
