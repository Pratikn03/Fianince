"""Plan s.9 / s.11 step 1: PRE-PERIOD ONLY. Eligible sets, activity floor, peg filter, lambda-hat, phi-hat, MDE and the
power rule; token_transfers coverage check; decoding validation; partition completeness.

usage: python -I power_rule.py E1|E3
Reads nothing after the last pre-period day (Store max_date). Writes data/uniswap/power_<EV>.json.
"""
import os, sys, json, math, glob, datetime as dt
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *  # noqa
from build_panel import *  # noqa
from statistics import NormalDist
import pyarrow.fs as pafs, pyarrow.parquet as pq


def events():
    e1 = Event("E1", "eth", t0=int(E1_TS.timestamp()), sat0=ts_of(2021, 11, 13))
    e3_t0 = ts_of(2023, 2, 18, 1, 52, 33)
    e3 = Event("E3", "arb", t0=e3_t0, sat0=ts_of(2023, 2, 18), post=(0, 2), post_cut=ts_of(2023, 3, 10))
    return {"E1": e1, "E3": e3}


def mde(gt, gc, lam, phi, alpha=0.0125, power=0.8):
    z = NormalDist().inv_cdf
    if lam <= 0 or gt == 0 or gc == 0:
        return float("inf")
    v = phi * (2 / (lam * 8 * gt) + 2 / (lam * 8 * gc))
    return math.exp((z(1 - alpha / 2) + z(power)) * math.sqrt(v))


def partition_check(chain, dates):
    rows = []
    for d in dates:
        m = json.load(open(os.path.join(DATA, chain, "meta", f"{d}.json")))
        rows.append(m)
    rows.sort(key=lambda m: m["date"])
    gaps, internal = [], []
    for a, b in zip(rows, rows[1:]):
        if b["blk_min"] != a["blk_max"] + 1:
            gaps.append((a["date"], b["date"], a["blk_max"], b["blk_min"]))
    for m in rows:
        if m["blk_count"] != m["blk_max"] - m["blk_min"] + 1:
            internal.append(m["date"])
        if m["logs_blk_min"] is not None and (m["logs_blk_min"] < m["blk_min"] or m["logs_blk_max"] > m["blk_max"]):
            internal.append(m["date"] + ":logs_outside")
    return {"n_days": len(rows), "first": rows[0]["date"], "last": rows[-1]["date"],
            "cross_day_gaps": gaps, "days_with_internal_gaps": internal,
            "bytes_read": int(sum(m["bytes_read"] for m in rows))}


def decode_validation(S, P, ev, n=5):
    """Compare 5 decoded v3 swaps (amounts, price, tx.from/to) with eth_getTransactionReceipt from public RPC."""
    t5 = P[P.venue == "v3_500"].pool.tolist()
    lst = ",".join(f"'{p}'" for p in t5)
    ex = S.q(f"""SELECT e.address, e.blk, e.txi, e.li, e.a0, e.a1, e.px, x.fa, x.ta FROM poolev e
                JOIN pooltx x USING (blk, txi) JOIN BT USING (blk)
                WHERE e.kind='v3swap' AND e.address IN ({lst}) AND BT.ts >= {ev.pre_start}
                  AND BT.ts < {ev.pre_start + 7 * DAY} ORDER BY hash(e.blk * 1000 + e.li) LIMIT 5""")
    out = []
    for _, r in ex.head(n).iterrows():
        tx = rpc(S.chain, "eth_getTransactionByBlockNumberAndIndex", [hex(int(r.blk)), hex(int(r.txi))])
        rc = rpc(S.chain, "eth_getTransactionReceipt", [tx["hash"]])
        lg = [l for l in rc["logs"] if int(l["logIndex"], 16) == int(r.li)][0]
        h = lg["data"][2:]
        w = [int(h[64 * k:64 * k + 64], 16) for k in range(len(h) // 64)]
        a0 = w[0] - (1 << 256) if w[0] >> 255 else w[0]
        a1 = w[1] - (1 << 256) if w[1] >> 255 else w[1]
        ok = (lg["address"].lower() == r.address and abs(a0 - r.a0) <= 1e-9 * abs(a0) + 1
              and abs(a1 - r.a1) <= 1e-9 * abs(a1) + 1 and abs((w[2] / 2 ** 96) ** 2 - r.px) <= 1e-9 * r.px
              and tx["from"].lower() == r.fa and (tx["to"] or "").lower() == r.ta)
        out.append({"tx": tx["hash"], "block": int(r.blk), "log_index": int(r.li), "match": bool(ok)})
    return out


def token_transfers_equiv(chain, date):
    if chain != "eth":
        return None
    s3fs = pafs.S3FileSystem(anonymous=True, region="us-east-2")
    toks = json.load(open(os.path.join(DATA, "tokens_eth.json")))
    addrs = {v[0] for v in toks.values()}
    sel = pafs.FileSelector(f"aws-public-blockchain/v1.0/eth/token_transfers/date={date}/")
    n = 0
    for f in s3fs.get_file_info(sel):
        t = pq.read_table(f.path, filesystem=s3fs, columns=["token_address"])
        n += sum(1 for a in t.column("token_address").to_pylist() if a and a.lower() in addrs)
    m = json.load(open(os.path.join(DATA, "eth", "meta", f"{date}.json")))
    return {"date": date, "token_transfers_rows_tokenset": n, "decoded_from_logs": m["n_transfers"]}


def coverage_check(S, ev, treated):
    """Share of Curve/DODO swap events in eligible pairs (first pre-period week) captured by the transfer classifier."""
    w0, w1 = ev.pre_start, ev.pre_start + 7 * DAY
    cd = S.q(f"""SELECT c.pool, c.blk, c.txi, c.t0, c.tids, c.nets FROM cdcov c JOIN BT USING (blk)
                WHERE BT.ts >= {w0} AND BT.ts < {w1}""")
    tset = set(treated)
    rows = []
    for _, r in cd.iterrows():
        tids, nets = r.tids, r.nets
        if tids is None or not hasattr(tids, "__len__") or len(tids) < 2:
            continue
        pos = [t for t, x in zip(tids, nets) if x is not None and x > 1e-12]
        neg = [t for t, x in zip(tids, nets) if x is not None and x < -1e-12]
        if len(pos) == 1 and len(neg) == 1:
            pr = (min(pos[0], neg[0]), max(pos[0], neg[0]))
            if pr in tset:
                rows.append({"blk": int(r.blk), "txi": int(r.txi), "tlo": pr[0], "thi": pr[1],
                             "venue": "curve" if r.t0 in CURVE_TOPICS else "dodo"})
    if not rows:
        return {"n_events": 0, "captured": 0, "share": None}
    df = pd.DataFrame(rows)
    S.con.register("CDR", df)
    cap = S.q("""SELECT c.venue, count(*) n, sum((t.blk IS NOT NULL)::INT) cap FROM CDR c LEFT JOIN
                 (SELECT DISTINCT blk, txi, tlo, thi FROM TRADES WHERE by_transfer) t
                 ON c.blk=t.blk AND c.txi=t.txi AND c.tlo=t.tlo AND c.thi=t.thi GROUP BY 1""")
    n, k = int(cap.n.sum()), int(cap.cap.sum())
    return {"window": [utc(w0), utc(w1)], "n_events": n, "captured": k, "share": k / n,
            "by_venue": cap.to_dict("records"), "threshold": 0.95, "passes": (k / n) >= 0.95}


def run(name):
    ev = events()[name]
    step0 = json.load(open(os.path.join(DATA, "step0.json")))
    pre_end_ts = ev.week_start(ev.pre[1] + 1)                     # exclusive
    max_date = day_iso(pre_end_ts - 1)
    ev.max_date = max_date
    S = Store(ev.chain, max_date)
    assert S.dates[-1] <= max_date
    P = pools_table(S, step0)
    treated, control, treated_no5 = eligible_pairs(S, P, ev, step0)
    res = {"event": name, "max_date_read": max_date, "pre_weeks": list(ev.pre), "pre_start": utc(ev.pre_start),
           "pre_end_exclusive": utc(pre_end_ts)}
    nm = lambda prs: [f"{S.sym_by_tid[a]}/{S.sym_by_tid[b]}" for a, b in prs]
    res["treated_candidates_with_5bp_before_pre"] = nm(treated)
    res["treated_candidates_without_5bp"] = nm(treated_no5)
    res["control_candidates_with_5bp_before_pre"] = nm(control)
    first_day = S.dates[0]
    t_from = int(dt.datetime.fromisoformat(first_day).replace(tzinfo=dt.timezone.utc).timestamp())
    res["trades"] = build_trades(S, P, treated + control, ev, t_from, pre_end_ts)
    restrict = "--restricted" in sys.argv
    classify(S, ev, ROUTERS_MAINNET if ev.chain == "eth" else ROUTERS_ARBITRUM, restrict_m3=restrict)
    res["m3_restricted_to_no_pair_transfer"] = restrict
    pan = weekly_panel(S, ev, treated, control, wlast=ev.pre[1])
    keep = activity_floor(pan, ev)
    peg_bad, peg_diag = peg_filter(S, P, ev, treated, ev.pre_start, pre_end_ts)
    res["peg_filter_pre"] = peg_diag
    pan["peg_excluded"] = [(p, w) in peg_bad for p, w in zip(pan.pair, pan.w)]
    pan["kept_pair"] = pan.pair.isin(keep)
    floor_tab = pan[pan.period == "pre"].groupby(["pair", "treated"]).n_trades.min().reset_index()
    floor_tab["name"] = [f"{S.sym_by_tid[int(p.split('-')[0])]}/{S.sym_by_tid[int(p.split('-')[1])]}" for p in floor_tab.pair]
    res["activity_floor_min_weekly_pair_trades"] = floor_tab[["name", "treated", "n_trades"]].to_dict("records")
    use = pan[pan.kept_pair & ~pan.peg_excluded & (pan.period == "pre")]
    GT = use[use.treated == 1].pair.nunique()
    GC = use[use.treated == 0].pair.nunique()
    res["G_T"], res["G_C"] = int(GT), int(GC)
    res["treated_pairs_final"] = sorted({n for n, p, t in zip(floor_tab.name, floor_tab.pair, floor_tab.treated)
                                         if t == 1 and p in keep})
    res["control_pairs_final"] = sorted({n for n, p, t in zip(floor_tab.name, floor_tab.pair, floor_tab.treated)
                                         if t == 0 and p in keep})
    lam = float(use[use.treated == 1].y1.mean()) if GT else 0.0
    lam_c = float(use[use.treated == 0].y1.mean()) if GC else 0.0
    # phi-hat: Pearson dispersion around pair means (pairs with positive mean), pre-period, treated and control
    g = use.groupby("pair").y1
    mu = g.transform("mean")
    m = mu > 0
    npar = int(use[m].pair.nunique())
    dof = int(m.sum()) - npar
    phi = float((((use.y1 - mu) ** 2)[m] / mu[m]).sum() / dof) if dof > 0 else float("nan")
    phi_use = max(1.0, phi) if not math.isnan(phi) else 1.0
    res["lambda_hat_treated"] = lam
    res["lambda_hat_control"] = lam_c
    res["phi_hat"] = phi
    res["phi_used"] = phi_use
    res["MDE_rate_ratio"] = {"phi_hat": mde(GT, GC, lam, phi_use), "phi=1": mde(GT, GC, lam, 1.0),
                             "phi=5": mde(GT, GC, lam, 5.0)}
    res["power_rule_triggers"] = bool(res["MDE_rate_ratio"]["phi_hat"] > 3)
    # the same rule on the unrestricted (A6) M3s class, for reference
    lam_u = float(use[use.treated == 1].y1_unrestricted.mean()) if GT else 0.0
    gu = use.groupby("pair").y1_unrestricted
    muu = gu.transform("mean"); mm = muu > 0
    dofu = int(mm.sum()) - int(use[mm].pair.nunique())
    phiu = float((((use.y1_unrestricted - muu) ** 2)[mm] / muu[mm]).sum() / dofu) if dofu > 0 else float("nan")
    res["unrestricted_M3s"] = {"lambda_hat_treated": lam_u, "phi_hat": phiu,
                               "MDE_rate_ratio": mde(GT, GC, lam_u, max(1.0, phiu) if phiu == phiu else 1.0),
                               "triggers": bool(mde(GT, GC, lam_u, max(1.0, phiu) if phiu == phiu else 1.0) > 3)}
    res["pre_period_entrants_by_class_treated"] = use[use.treated == 1][
        ["y1", "y1_m3", "y1_unrestricted", "y1_m3_unrestricted", "y1_m4", "y1_retail", "y1_x", "n_ent", "n_m1", "n_m2",
         "n_trades"]].sum().astype(int).to_dict()
    res["pre_period_entrants_by_class_control"] = use[use.treated == 0][
        ["y1", "y1_m3", "y1_unrestricted", "y1_m3_unrestricted", "y1_m4", "y1_retail", "y1_x", "n_ent", "n_m1", "n_m2",
         "n_trades"]].sum().astype(int).to_dict()
    res["pre_panel_by_pair"] = use.groupby(["pair", "treated"]).agg(
        y1=("y1", "sum"), n_trades=("n_trades", "sum"), vol_usd=("vol_usd", "sum")).reset_index().to_dict("records")
    res["coverage_check"] = coverage_check(S, ev, [tuple(map(int, p.split("-"))) for p in keep if
                                                    (int(p.split("-")[0]), int(p.split("-")[1])) in set(treated)])
    res["partition_check"] = partition_check(ev.chain, S.dates)
    try:
        res["decode_validation"] = decode_validation(S, P, ev)
    except Exception as e:  # noqa: BLE001
        res["decode_validation"] = f"failed: {e!r}"[:300]
    if ev.chain == "eth":
        res["token_transfers_equivalence"] = token_transfers_equiv("eth", day_iso(ev.pre_start))
    pan.to_parquet(os.path.join(DATA, f"pre_panel_{name}.parquet"))
    json.dump(res, open(os.path.join(DATA, f"power_{name}{'_restricted' if restrict else ''}.json"), "w"), indent=1,
              default=str)
    print(json.dumps({k: res[k] for k in ["G_T", "G_C", "lambda_hat_treated", "phi_hat", "MDE_rate_ratio",
                                          "power_rule_triggers", "treated_pairs_final"]}, indent=1, default=str))
    print("coverage", res["coverage_check"])


if __name__ == "__main__":
    run(sys.argv[1])
