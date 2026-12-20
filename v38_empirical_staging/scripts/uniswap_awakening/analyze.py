"""Steps 2-4 over the full windows: H1-H4 (Holm), secondary (BH), event studies, placebos, RI, wild bootstrap,
decomposition D, Y3 edges, robustness, S6, and the plan's s.10 interpretation rule, applied mechanically.

usage: python -I analyze.py [--B 9999]
Writes results/uniswap_awakening.json and results/UNISWAP_SUMMARY.txt.
"""
from __future__ import annotations
import os, sys, json, math, argparse, datetime as dt
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *  # noqa
from build_panel import *  # noqa
from power_rule import events
import econ
import numpy as np, pandas as pd

ap = argparse.ArgumentParser()
ap.add_argument("--B", type=int, default=9999)
ap.add_argument("--only", default="")
ARGS, _ = ap.parse_known_args()
B = ARGS.B
RNG = np.random.default_rng(20261220)
STEP0 = json.load(open(os.path.join(DATA, "step0.json")))
LOG = []


def restrict_for(chain):
    """Coverage-check outcome per chain (plan s.7 fallback, AMENDMENTS A15): True -> M3 restricted."""
    f = os.path.join(DATA, f"power_{'E1' if chain == 'eth' else 'E3'}.json")
    if not os.path.exists(f):
        return True
    cc = json.load(open(f)).get("coverage_check", {})
    return not bool(cc.get("passes"))


def log(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True)
    LOG.append(s)


def pname(S, p):
    a, b = map(int, p.split("-"))
    return f"{S.sym_by_tid[a]}/{S.sym_by_tid[b]}"


# ------------------------------------------------------------------------------------------------ assembly
def assemble(ev: Event, S: Store, P, t_from, lookback=None, since=None, drop_addrs=None, unit="eoa", t_to=None,
             pairs=None):
    """Trades -> classes -> weekly panel; returns (panel, treated, control, meta)."""
    if pairs is None:
        treated, control, no5 = eligible_pairs(S, P, ev, STEP0)
    else:
        treated, control, no5 = pairs
    t_end = t_to or ev.week_start(ev.post[1] + 1)
    if ev.post_cut:
        t_end = min(t_end, ev.post_cut)
    meta = build_trades(S, P, treated + control, ev, t_from, t_end)
    con = S.con
    if ev.drop_days:
        lst = ",".join(f"'{d}'" for d in ev.drop_days)
        con.execute(f"DELETE FROM TRADES WHERE strftime(to_timestamp(ts) AT TIME ZONE 'UTC', '%Y-%m-%d') IN ({lst})")
    if drop_addrs is not None:
        con.register("DROPA", pd.DataFrame({"fa": sorted(drop_addrs)}))
        con.execute("DELETE FROM TRADES WHERE fa IN (SELECT fa FROM DROPA)")
    if unit == "contract":
        rl = ",".join(f"'{r}'" for r in (ROUTERS_MAINNET if S.chain == "eth" else ROUTERS_ARBITRUM))
        con.execute(f"UPDATE TRADES SET fa = ta WHERE ta <> '' AND ta NOT IN ({rl}) AND ta IS NOT NULL")
        con.execute("""CREATE OR REPLACE VIEW swapedges_unit AS
                       SELECT CASE WHEN NOT is_router AND to_address <> '' THEN to_address ELSE from_address END from_address,
                              to_address, is_router, n, dte FROM swapedges""")
    classify(S, ev, ROUTERS_MAINNET if S.chain == "eth" else ROUTERS_ARBITRUM, lookback_days=lookback, since_ts=since,
             swap_view="swapedges_unit" if unit == "contract" else "swapedges", restrict_m3=restrict_for(S.chain))
    pan = weekly_panel(S, ev, treated, control)
    return pan, treated, control, meta


def finalize(pan, ev, keep, peg_bad):
    d = pan[pan.pair.isin(keep)].copy()
    d["peg_excluded"] = [(p, w) in peg_bad for p, w in zip(d.pair, d.w)]
    d = d[~d.peg_excluded]
    if ev.post_cut:
        d = d[d.w <= ev.post[1]]
    return d


def did_sample(d, ev):
    return d[d.period.isin(["pre", "post"])].copy()


def ppml_safe(d, y, **kw):
    try:
        if d[d.treated == 1][y].sum() == 0:
            return {"note": f"no {y} events among treated pairs in the sample; PPML coefficient not identified",
                    "sum_y_treated": 0, "sum_y_control": float(d[d.treated == 0][y].sum())}
        return econ.ppml_did(d, y, RNG, B=B, **kw)
    except Exception as e:  # noqa: BLE001
        return {"error": repr(e)[:300]}


def ols_safe(d, y, **kw):
    try:
        dd = d.copy()
        dd["D"] = dd.treated * dd.post
        return econ.ols_fe_did(dd, y, "D", RNG, B=B, **kw)
    except Exception as e:  # noqa: BLE001
        return {"error": repr(e)[:300]}


# ------------------------------------------------------------------------------------------------ D and Y3
def decomposition(S, ev, treated_kept):
    """1 bp pool USD volume in post weeks by trader class at the trader's first 1 bp week (AMENDMENTS A11)."""
    con = S.con
    wk = week_expr(ev)
    pr = pd.DataFrame([tuple(map(int, p.split("-"))) for p in treated_kept], columns=["tlo", "thi"])
    con.register("PRT", pr)
    st = ",".join(str(S.tid_by_sym[s]) for s in STABLES if s in S.tid_by_sym) or "-1"
    weth, wbtc = S.tid_by_sym.get("WETH", -1), S.tid_by_sym.get("WBTC", -1)
    con.execute(f"""CREATE OR REPLACE TEMP TABLE S1BP AS
        SELECT s.*, bt.ts, {wk.replace('ts', 'bt.ts')} w FROM SWP2 s JOIN BT bt USING (blk)
        JOIN PRT ON s.tlo=PRT.tlo AND s.thi=PRT.thi WHERE s.venue='v3_100'""")
    con.execute(f"""CREATE OR REPLACE TEMP TABLE S1BP2 AS SELECT s.*,
        CASE WHEN s.tid0 IN ({st}) THEN abs(s.x0) WHEN s.tid1 IN ({st}) THEN abs(s.x1)
             WHEN s.tid0={weth} THEN abs(s.x0)*coalesce(e.p,0) WHEN s.tid1={weth} THEN abs(s.x1)*coalesce(e.p,0)
             WHEN s.tid0={wbtc} THEN abs(s.x0)*coalesce(c.p,0)*coalesce(e.p,0)
             WHEN s.tid1={wbtc} THEN abs(s.x1)*coalesce(c.p,0)*coalesce(e.p,0) END usd
        FROM S1BP s ASOF LEFT JOIN ETHUSD_B e ON s.blk >= e.blk ASOF LEFT JOIN BTCETH_B c ON s.blk >= c.blk""")
    r = S.q(f"""WITH F AS (SELECT tlo, thi, fa, min(w) w1 FROM S1BP2 WHERE w BETWEEN {ev.post[0]} AND {ev.post[1]}
                         GROUP BY 1,2,3),
               V AS (SELECT tlo, thi, fa, sum(usd) usd, count(*) n FROM S1BP2 WHERE w BETWEEN {ev.post[0]} AND {ev.post[1]}
                     GROUP BY 1,2,3)
          SELECT V.tlo, V.thi, V.fa, V.usd, V.n, F.w1, c.dcls, c.m3s, c.xcls, c.m1_uni
          FROM V JOIN F USING (tlo, thi, fa) LEFT JOIN CLS3 c ON c.tlo=F.tlo AND c.thi=F.thi AND c.fa=F.fa AND c.w=F.w1""")
    r["dcls"] = r.dcls.fillna("UNCLASSIFIED")   # e.g. 1bp swap whose tx was not a pair trade (< $10, zero side)
    tot = float(r.usd.sum())
    shares = (r.groupby("dcls").usd.sum() / tot).to_dict() if tot > 0 else {}
    out = {"total_1bp_usd_post": tot, "n_traders": int(len(r)), "n_swaps": int(r.n.sum()),
           "shares": {k: float(v) for k, v in shares.items()},
           "share_M3s_subset": float(r[r.m3s.fillna(False)].usd.sum() / tot) if tot else None,
           "share_X_overlay": float(r[r.xcls.fillna(False)].usd.sum() / tot) if tot else None,
           "share_M1_uniswap_subset": float(r[(r.dcls == "M1") & r.m1_uni.fillna(False)].usd.sum() / tot) if tot else None,
           "by_pair": {pname(S, f"{a}-{b}"): float(g.usd.sum()) for (a, b), g in r.groupby(["tlo", "thi"])}}
    return out


def y3_edges(S, ev, treated_kept):
    """Gross edges of Uniswap swaps by entrants (all classes) in their first 4 weeks, treated pairs (AMENDMENTS A7)."""
    con = S.con
    wk = week_expr(ev)
    pr = pd.DataFrame([tuple(map(int, p.split("-"))) for p in treated_kept], columns=["tlo", "thi"])
    con.register("PRT3", pr)
    # mids per pool, oriented as thi per tlo, in token units
    dcase = lambda col: "CASE " + col + " " + " ".join(f"WHEN {t} THEN {d}" for t, d in S.dec_by_tid.items()) + " END"
    con.execute(f"""CREATE OR REPLACE TEMP TABLE MIDS AS
        SELECT e.address pool, e.blk, e.li,
               CASE WHEN e.kind IN ('v3swap','v3init') THEN e.px ELSE e.r1/e.r0 END
                 * pow(10, ({dcase('POOLS.tid0')}) - ({dcase('POOLS.tid1')})) p01, POOLS.tid0, POOLS.tlo, POOLS.thi
        FROM poolev e JOIN POOLS ON e.address=POOLS.pool JOIN PRT3 ON POOLS.tlo=PRT3.tlo AND POOLS.thi=PRT3.thi
        WHERE e.kind IN ('v3swap','v3init','v2sync') AND POOLS.venue IN ('v3_100','v3_500','v3_3000','v3_10000','univ2','sushi')
          AND (e.kind <> 'v2sync' OR e.r0 > 0)""")
    con.execute("""CREATE OR REPLACE TEMP TABLE MIDS2 AS SELECT pool, blk, last(CASE WHEN tid0=tlo THEN p01 ELSE 1.0/p01 END
                   ORDER BY li) mid FROM MIDS GROUP BY 1,2 ORDER BY 1,2""")
    # entrant swaps (first 4 weeks from entry week) in treated pairs
    con.execute(f"""CREATE OR REPLACE TEMP TABLE ESW AS
        SELECT s.*, bt.ts, {wk.replace('ts', 'bt.ts')} w, c.w ew, c.m3s, c.dcls
        FROM SWP2 s JOIN BT bt USING (blk) JOIN PRT3 ON s.tlo=PRT3.tlo AND s.thi=PRT3.thi
        JOIN CLS3 c ON c.tlo=s.tlo AND c.thi=s.thi AND c.fa=s.fa AND c.grp='ENT'
        WHERE {wk.replace('ts', 'bt.ts')} BETWEEN c.w AND c.w + 3""")
    # pool USD volume per day for weights (stable pairs: token units ~ USD; pegged ETH/BTC pairs: in thi units)
    con.execute("""CREATE OR REPLACE TEMP TABLE PVOL AS
        SELECT s.pool, (bt.ts//86400) d, sum(abs(CASE WHEN s.tid0=s.thi THEN s.x0 ELSE s.x1 END)) v
        FROM SWP2 s JOIN BT bt USING (blk) JOIN PRT3 ON s.tlo=PRT3.tlo AND s.thi=PRT3.thi GROUP BY 1,2""")
    con.execute("""CREATE OR REPLACE TEMP TABLE OTHERP AS
        SELECT DISTINCT a.pool, b.pool other FROM (SELECT DISTINCT pool, tlo, thi FROM MIDS) a
        JOIN (SELECT DISTINCT pool, tlo, thi FROM MIDS) b ON a.tlo=b.tlo AND a.thi=b.thi AND a.pool<>b.pool""")
    con.execute("""CREATE OR REPLACE TEMP TABLE ESW2 AS
        SELECT e.pool, e.blk, e.txi, e.li, e.fa, e.tlo, e.thi, e.tid0, e.x0, e.x1, e.fee_bp, e.venue, e.w, e.ew, e.m3s, e.dcls,
               e.ts, o.other FROM ESW e JOIN OTHERP o ON o.pool=e.pool""")
    con.execute("""CREATE OR REPLACE TEMP TABLE ESW3 AS
        SELECT e.*, m.mid FROM ESW2 e ASOF LEFT JOIN MIDS2 m ON e.other=m.pool AND e.blk - 1 >= m.blk""")
    con.execute("""CREATE OR REPLACE TEMP TABLE ESW4 AS
        SELECT e.*, coalesce((SELECT sum(v) FROM PVOL p WHERE p.pool=e.other AND p.d >= e.ts//86400 - 7
                               AND p.d < e.ts//86400), 0) wgt FROM ESW3 e WHERE e.mid IS NOT NULL AND e.mid > 0""")
    con.execute("""CREATE OR REPLACE TEMP TABLE EDGE AS
        SELECT pool, blk, txi, li, any_value(fa) fa, any_value(tlo) tlo, any_value(thi) thi, any_value(tid0) tid0,
               any_value(x0) x0, any_value(x1) x1, any_value(fee_bp) fee_bp, any_value(venue) venue, any_value(w) w,
               any_value(ew) ew, any_value(m3s) m3s, any_value(dcls) dcls,
               CASE WHEN sum(wgt) > 0 THEN sum(wgt*mid)/sum(wgt) ELSE avg(mid) END ref
        FROM ESW4 GROUP BY 1,2,3,4""")
    e = S.q("SELECT * FROM EDGE")
    if e.empty:
        return e
    # trader amounts in (tlo, thi): trader inflow = -pool inflow
    lo_in = np.where(e.tid0 == e.tlo, -e.x0, -e.x1)    # trader receives (+) / pays (-) tlo
    hi_in = np.where(e.tid0 == e.tlo, -e.x1, -e.x0)
    val_lo = lo_in * e.ref                              # in thi units
    recv = np.where(val_lo > 0, val_lo, 0) + np.where(hi_in > 0, hi_in, 0)
    paid = -(np.where(val_lo < 0, val_lo, 0) + np.where(hi_in < 0, hi_in, 0))
    e["net_edge_bp"] = np.where(paid > 0, 1e4 * (recv - paid) / paid, np.nan)
    e["gross_edge_bp"] = e.net_edge_bp + e.fee_bp
    e["inband"] = ((e.gross_edge_bp > 1) & (e.gross_edge_bp <= 5)).astype(float)
    e["pair"] = e.tlo.astype(str) + "-" + e.thi.astype(str)
    e["entry_period"] = np.select([e.ew.between(*ev.pre), e.ew.between(*ev.post)], ["pre", "post"], "ann")
    return e.dropna(subset=["gross_edge_bp"])


def h3_tests(e):
    out = {}
    if e is None or e.empty:
        return {"note": "no entrant swaps with a reference mid"}
    a = e[e.entry_period == "post"].copy()
    a["M3s"] = a.m3s.astype(float)
    b = e[(e.entry_period.isin(["pre", "post"])) & e.m3s].copy()
    b["post"] = (b.entry_period == "post").astype(float)
    desc = e.groupby(["entry_period", "m3s"]).agg(n=("inband", "size"), inband_share=("inband", "mean"),
                                                   median_gross_edge_bp=("gross_edge_bp", "median")).reset_index()
    out["descriptives"] = desc.to_dict("records")
    for lab, d, reg in [("a_M3s_vs_other_classes_post", a, "M3s"), ("b_M3s_post_vs_pre", b, "post")]:
        if d.empty or d[reg].nunique() < 2 or d.pair.nunique() < 2:
            out[lab] = {"note": "not estimable (no variation or < 2 pair clusters)", "n": int(len(d)),
                        "n_pairs": int(d.pair.nunique()) if not d.empty else 0}
            continue
        try:
            X, _ = econ.design(d, [reg], fe=("pair",))
            r = econ.wcr(X, d.inband.to_numpy(float), d.pair.to_numpy(), 0, RNG, B=B)
            r.update({"n_swaps": int(len(d)), "n_pairs": int(d.pair.nunique()),
                      "n_addresses": int(d.fa.nunique())})
            out[lab] = r
        except Exception as ex:  # noqa: BLE001
            out[lab] = {"error": repr(ex)[:300]}
    pa_ = out.get("a_M3s_vs_other_classes_post", {}).get("p_wcr_boot")
    pb_ = out.get("b_M3s_post_vs_pre", {}).get("p_wcr_boot")
    ba = out.get("a_M3s_vs_other_classes_post", {}).get("beta")
    bb = out.get("b_M3s_post_vs_pre", {}).get("beta")
    if pa_ is not None and pb_ is not None:
        out["p_H3_IUT"] = max(pa_, pb_)
        out["direction_positive"] = bool(ba > 0 and bb > 0)
    else:
        out["p_H3_IUT"] = float("nan")
        out["direction_positive"] = None
    return out


# ------------------------------------------------------------------------------------------------ S6
def s6_ridge(S, ev, pan, treated_kept, control_kept):
    """LOPO ridge R^2 for the post-minus-pre change in Y1 across treated pairs: (P) pool features vs (A) address
    features (AMENDMENTS A11)."""
    con = S.con
    pre0, pre1 = ev.pre_start, ev.week_start(ev.pre[1] + 1)
    rows = []
    for p in treated_kept:
        a, b = map(int, p.split("-"))
        dp = pan[pan.pair == p]
        dy = dp[dp.period == "post"].y1.mean() - dp[dp.period == "pre"].y1.mean()
        f = S.q(f"""SELECT count(*) n, sum(coalesce(usd,0)) v FROM TRADES t WHERE tlo={a} AND thi={b}
                    AND ts >= {pre0} AND ts < {pre1}""").iloc[0]
        mids = S.q(f"""SELECT (bt.ts//3600) h, last(mid ORDER BY m.blk) mid FROM MIDS2 m JOIN BT bt USING (blk)
                       WHERE m.pool IN (SELECT pool FROM POOLS WHERE tlo={a} AND thi={b} AND venue='v3_500')
                         AND bt.ts >= {pre0} AND bt.ts < {pre1} GROUP BY 1 ORDER BY 1""")
        vol = float(np.std(np.diff(np.log(mids.mid.to_numpy())))) if len(mids) > 2 else np.nan
        bounce = S.q(f"""SELECT median(abs(ln(r))) b FROM (SELECT mid / lag(mid) OVER (ORDER BY blk) r FROM MIDS2
                         WHERE pool IN (SELECT pool FROM POOLS WHERE tlo={a} AND thi={b} AND venue='v3_500')) x
                         WHERE r > 0""").b.iloc[0]
        dd = S.q(f"""SELECT (ts//86400) d, sum(coalesce(usd,0)) v FROM TRADES WHERE tlo={a} AND thi={b}
                     AND ts >= {pre0} AND ts < {pre1} GROUP BY 1 ORDER BY 1""")
        dm = mids.assign(d=mids.h // 24).groupby("d").mid.last()
        amihud = (dm.pct_change().abs()).reindex(dd.d.to_numpy()).to_numpy() / np.maximum(dd.v.to_numpy(), 1)
        depth = -np.log(np.nanmedian(amihud) + 1e-18) if np.isfinite(np.nanmedian(amihud)) else np.nan
        # (A) sophisticated operators in pairs sharing a token (sample pairs), pre-period
        share = [q for q in treated_kept + control_kept if q != p and set(map(int, q.split("-"))) & {a, b}]
        if share:
            cond = " OR ".join(f"(tlo={x.split('-')[0]} AND thi={x.split('-')[1]})" for x in share)
            A = S.q(f"""WITH T AS (SELECT fa, sum(coalesce(usd,0)) v FROM TRADES WHERE ({cond}) AND ts >= {pre0}
                                   AND ts < {pre1} GROUP BY 1),
                        W AS (SELECT from_address fa, sum(n) n, sum(CASE WHEN NOT is_router THEN n ELSE 0 END) nd
                              FROM swapedges WHERE dte >= '{day_iso(pre0)}' AND dte < '{day_iso(pre1)}' GROUP BY 1)
                        SELECT count(*) k, sum(T.v) v FROM T JOIN W USING (fa) WHERE W.n >= 50 AND W.nd >= 0.5*W.n""").iloc[0]
            ka, va = float(A.k), float(A.v or 0)
        else:
            ka, va = 0.0, 0.0
        rows.append({"pair": pname(S, p), "dY1": dy, "P_vol": vol, "P_logvol": math.log1p(f.v or 0),
                     "P_logn": math.log1p(f.n), "P_spread": float(bounce) if bounce is not None else np.nan,
                     "P_depth": depth, "A_nsoph": math.log1p(ka), "A_logvol": math.log1p(va)})
    df = pd.DataFrame(rows)
    out = {"features": df.to_dict("records")}
    if len(df) < 4:
        out["note"] = f"only {len(df)} treated pairs: LOPO ridge not meaningful; reported as not estimable"
        return out

    def lopo_r2(X, y, lam=1.0):
        n = len(y)
        pred = np.empty(n)
        for i in range(n):
            m = np.arange(n) != i
            Xm, ym = X[m], y[m]
            mu, sd = Xm.mean(0), Xm.std(0) + 1e-12
            Z = (Xm - mu) / sd
            beta = np.linalg.solve(Z.T @ Z + lam * np.eye(Z.shape[1]), Z.T @ (ym - ym.mean()))
            pred[i] = ym.mean() + ((X[i] - mu) / sd) @ beta
        base = np.array([y[np.arange(n) != i].mean() for i in range(n)])
        return 1 - np.sum((y - pred) ** 2) / np.sum((y - base) ** 2)
    df2 = df.dropna()
    XP = df2[["P_vol", "P_logvol", "P_logn", "P_spread", "P_depth"]].to_numpy(float)
    XA = df2[["A_nsoph", "A_logvol"]].to_numpy(float)
    y = df2.dY1.to_numpy(float)
    if len(y) < 4 or np.std(y) == 0:
        out["note"] = "fewer than 4 complete pairs or no variation in dY1"
        return out
    rP, rA = lopo_r2(XP, y), lopo_r2(XA, y)
    diffs = []
    for _ in range(999):
        idx = RNG.integers(0, len(y), len(y))
        u = np.unique(idx)
        if len(u) < 4 or np.std(y[u]) == 0:
            continue
        diffs.append(lopo_r2(XA[u], y[u]) - lopo_r2(XP[u], y[u]))
    diffs = np.array(diffs)
    out.update({"n_pairs": int(len(y)), "R2_P": float(rP), "R2_A": float(rA), "diff_A_minus_P": float(rA - rP),
                "boot_ci_diff": [float(np.percentile(diffs, 2.5)), float(np.percentile(diffs, 97.5))] if len(diffs) else None,
                "boot_p_one_sided_le0": float(np.mean(diffs <= 0)) if len(diffs) else None})
    return out


# ------------------------------------------------------------------------------------------------ event driver
def run_event(ev: Event, label, with_extras=True, pairs_override=None, store=None):
    res = {"event": label}
    t_last = ev.week_start(ev.post[1] + 1)
    if ev.post_cut:
        t_last = min(t_last, ev.post_cut)
    S = store or Store(ev.chain, day_iso(t_last - 1))
    P = pools_table(S, STEP0)
    t_from = int(dt.datetime.fromisoformat(S.dates[0]).replace(tzinfo=dt.timezone.utc).timestamp())
    lb_need = ev.pre_start - (ev.lookback_days + 1) * DAY
    res["data_first_day"], res["data_last_day"] = S.dates[0], S.dates[-1]
    res["lookback_fully_covered"] = bool(t_from <= lb_need)
    pan, treated, control, tm = assemble(ev, S, P, t_from, pairs=pairs_override)
    res["trades"] = tm
    keep = activity_floor(pan, ev)
    peg_bad, peg_diag = peg_filter(S, P, ev, [tuple(map(int, p.split("-"))) for p in keep
                                             if tuple(map(int, p.split("-"))) in set(treated)],
                                   ev.pre_start, t_last)
    d = finalize(pan, ev, keep, peg_bad)
    tk = sorted(d[d.treated == 1].pair.unique())
    ck = sorted(d[d.treated == 0].pair.unique())
    res["eligible_treated_before_floor"] = [f"{S.sym_by_tid[a]}/{S.sym_by_tid[b]}" for a, b in treated]
    res["eligible_control_before_floor"] = [f"{S.sym_by_tid[a]}/{S.sym_by_tid[b]}" for a, b in control]
    res["treated_pairs"] = [pname(S, p) for p in tk]
    res["control_pairs"] = [pname(S, p) for p in ck]
    res["G_T"], res["G_C"] = len(tk), len(ck)
    res["peg_filter"] = {pname(S, k): v for k, v in peg_diag.items()}
    res["n_pair_weeks_peg_excluded"] = int(len(peg_bad))
    ds = did_sample(d, ev)
    res["weekly_counts_treated"] = d[d.treated == 1].groupby("w")[["y1", "y1_unrestricted", "y1_m3", "y1_m4", "y1_retail", "y1_x", "n_ent",
                                                                  "n_m1", "n_m2", "n_trades"]].sum().reset_index().to_dict("records")
    res["weekly_counts_control"] = d[d.treated == 0].groupby("w")[["y1", "y1_unrestricted", "y1_m3", "y1_m4", "y1_retail", "y1_x", "n_ent",
                                                                  "n_m1", "n_m2", "n_trades"]].sum().reset_index().to_dict("records")
    log(label, "G_T", len(tk), "G_C", len(ck), "obs", len(ds))
    res["Y1"] = ppml_safe(ds, "y1")
    log(label, "Y1", {k: res["Y1"].get(k) for k in ["rate_ratio", "p_score_boot", "score_boot_ci_rr", "p_ri", "note"]})
    if not with_extras:
        res["Y2"] = ols_safe(ds, "y2")
        res["Yall"] = ols_safe(ds, "yall")
        return res, S, P, d
    res["Y2"] = ols_safe(ds, "y2")
    res["Yall"] = ols_safe(ds, "yall")
    res["m3_restricted_to_no_pair_transfer"] = restrict_for(S.chain)
    res["Y1_unrestricted_supplementary"] = ppml_safe(ds, "y1_unrestricted")
    res["Y1_M3_all"] = ppml_safe(ds, "y1_m3")
    res["Y1_M4"] = ppml_safe(ds, "y1_m4")
    res["Y1_retail"] = ppml_safe(ds, "y1_retail")
    res["Y1_X"] = ppml_safe(ds, "y1_x")
    # event study on all weeks
    try:
        es_d = d[d.w.between(ev.pre[0], ev.post[1])]
        es_d = econ.drop_separated(es_d, "y1")
        joint = [w for w in range(-8, -1) if w != -3]
        res["event_study_Y1"] = econ.ppml_event_study(es_d, "y1", -3, RNG, joint=joint, B=B)
    except Exception as e:  # noqa: BLE001
        res["event_study_Y1"] = {"error": repr(e)[:300]}
    # M4 share of entrants in treated post weeks (s.10 uninformative rule; AMENDMENTS A12)
    tp = d[(d.treated == 1) & (d.period == "post")]
    res["post_treated_entrants"] = {"n_ent": int(tp.n_ent.sum()), "M4": int(tp.y1_m4.sum()), "M3": int(tp.y1_m3.sum()),
                                    "M3s": int(tp.y1.sum()), "retail": int(tp.y1_retail.sum()), "X": int(tp.y1_x.sum()),
                                    "M4_share": float(tp.y1_m4.sum() / tp.n_ent.sum()) if tp.n_ent.sum() else None}
    res["D"] = decomposition(S, ev, tk)
    e = y3_edges(S, ev, tk)
    res["Y3_H3"] = h3_tests(e)
    res["S6"] = s6_ridge(S, ev, d, tk, ck)
    # 1bp pool creation times for treated pairs (PoolCreated, mainnet from AWS logs; Arbitrum from RPC step 0)
    res["one_bp_pools"] = {}
    for p in tk:
        a, b = map(int, p.split("-"))
        row = P[(P.tlo == a) & (P.thi == b) & (P.venue == "v3_100")]
        if row.empty:
            continue
        c = row.created.iloc[0]
        if isinstance(c, tuple):
            c = block_ts("arb", c[1]) if S.chain == "arb" else None
        res["one_bp_pools"][pname(S, p)] = utc(int(c)) if c is not None and not pd.isna(c) else None
    d.to_parquet(os.path.join(DATA, f"panel_{label}.parquet"))
    return res, S, P, d


def robustness(ev, S, P, label, treated, control, keep_pairs, peg_bad):
    out = {}
    t_from = int(dt.datetime.fromisoformat(S.dates[0]).replace(tzinfo=dt.timezone.utc).timestamp())
    variants = {
        "lookback_365": dict(lookback=365),
        "lookback_since_v3": dict(since=(int(dt.datetime.fromisoformat(STEP0["mainnet_v3_factory_first_event_ts"][:19])
                                             .replace(tzinfo=dt.timezone.utc).timestamp()) if ev.chain == "eth"
                                         else ts_of(2021, 6, 1, 14, 20, 17))),
        "unit_executing_contract": dict(unit="contract"),
    }
    for name, kw in variants.items():
        try:
            if name == "lookback_365" and t_from > ev.pre_start - 366 * DAY:
                out[name] = {"note": f"data start {S.dates[0]} does not cover a 365-day lookback for all weeks"}
                if ev.chain == "eth":
                    continue
            pan, _, _, _ = assemble(ev, S, P, t_from, pairs=(treated, control, []), **kw)
            d = finalize(pan, ev, keep_pairs, peg_bad)
            ds = did_sample(d, ev)
            out[name] = {"Y1": ppml_safe(ds, "y1", ci=False, ri=False), "Y2": ols_safe(ds, "y2", ci=False, ri=False)}
            log(label, name, out[name]["Y1"].get("rate_ratio"), out[name]["Y1"].get("p_score_boot"))
        except Exception as e:  # noqa: BLE001
            out[name] = {"error": repr(e)[:300]}
    # drop the top 0.1% of weekly DEX swap counts (addresses), any week in the event window
    try:
        w0, w1 = day_iso(ev.pre_start), day_iso(ev.week_start(ev.post[1] + 1) - 1)
        top = S.q(f"""WITH W AS (SELECT from_address fa, (epoch(dte::DATE) - {ev.sat0})//{WEEK} w, sum(n) n FROM swapedges
                                WHERE dte BETWEEN '{w0}' AND '{w1}' GROUP BY 1,2),
                      Q AS (SELECT w, quantile_cont(n, 0.999) q FROM W GROUP BY 1)
                      SELECT DISTINCT fa FROM W JOIN Q USING (w) WHERE W.n > Q.q""")
        pan, _, _, _ = assemble(ev, S, P, t_from, pairs=(treated, control, []), drop_addrs=set(top.fa))
        d = finalize(pan, ev, keep_pairs, peg_bad)
        ds = did_sample(d, ev)
        out["drop_top_0.1pct_weekly_swappers"] = {"n_addresses_dropped": int(len(top)),
                                                   "Y1": ppml_safe(ds, "y1", ci=False, ri=False), "Y2": ols_safe(ds, "y2", ci=False, ri=False)}
    except Exception as e:  # noqa: BLE001
        out["drop_top_0.1pct_weekly_swappers"] = {"error": repr(e)[:300]}
    out["unit_eoa_cluster_deployer_funder"] = {"note": "not run: needs full-history contract deployers and first "
                                               "incoming-ETH funders (traces back to 2015); see AMENDMENTS A12"}
    return out


def part_E1():
    evs = events()
    R = {}
    e1 = evs["E1"]
    r1, S1, P1, d1 = run_event(e1, "E1")
    R["E1"] = r1
    treated1, control1, _ = eligible_pairs(S1, P1, e1, STEP0)
    keep1 = set(d1.pair.unique())
    pb, _ = peg_filter(S1, P1, e1, [tuple(map(int, p.split("-"))) for p in keep1 if
                                    tuple(map(int, p.split("-"))) in set(treated1)], e1.pre_start,
                       e1.week_start(e1.post[1] + 1))
    R["E1"]["robustness"] = robustness(e1, S1, P1, "E1", treated1, control1, keep1, pb)
    pl = Event("E1_placebo_-10w", "eth", t0=e1.sat0 - 70 * DAY, sat0=e1.sat0 - 70 * DAY, partial_week0=False)
    rp, *_ = run_event(pl, "E1_placebo_-10w", with_extras=False, store=S1)
    R["E1_placebo_-10w"] = rp
    R["E1_placebo_-18w"] = {"note": "invalid by the plan's own rule: pseudo pre-period (1 May-25 Jun 2021) contains the "
                                    "v3 launch (2021-05-04T19:27:00Z, block 12369621) and no pair had a v3 5 bp pool "
                                    "before 1 May 2021 (empty eligible set). Not estimated. AMENDMENTS A4."}
    d1.to_parquet(os.path.join(DATA, "panel_E1_final.parquet"))
    R["log_E1"] = list(LOG)
    json.dump(R, open(os.path.join(DATA, "raw_E1.json"), "w"), indent=1, default=str)


def part_E3():
    evs = events()
    R = {}
    e1, e3 = evs["E1"], evs["E3"]
    r3, S3, P3, d3 = run_event(e3, "E3")
    R["E3"] = r3
    treated3, control3, _ = eligible_pairs(S3, P3, e3, STEP0)
    keep3 = set(d3.pair.unique())
    pb3, _ = peg_filter(S3, P3, e3, [tuple(map(int, p.split("-"))) for p in keep3 if
                                     tuple(map(int, p.split("-"))) in set(treated3)], e3.pre_start, e3.post_cut)
    rob3 = robustness(e3, S3, P3, "E3", treated3, control3, keep3, pb3)
    drop = [(dt.date(2023, 3, 10) + dt.timedelta(days=k)).isoformat() for k in range(8)] + \
           [(dt.date(2023, 3, 23) + dt.timedelta(days=k)).isoformat() for k in range(9)]
    e3b = Event("E3_post0-7_dropdays", "arb", t0=e3.t0, sat0=e3.sat0, post=(0, 7), drop_days=tuple(drop))
    S3b = Store("arb", day_iso(e3b.week_start(8) - 1))
    try:
        rb, *_ = run_event(e3b, "E3_post0-7_dropdays", with_extras=False, store=S3b,
                           pairs_override=(treated3, control3, []))
        rob3["post_weeks_0_7_drop_depeg_airdrop_days"] = rb
    except Exception as ex:  # noqa: BLE001
        rob3["post_weeks_0_7_drop_depeg_airdrop_days"] = {"error": repr(ex)[:300]}
    R["E3"]["robustness"] = rob3
    for k, lag in (("-10w", 70), ("-18w", 126)):
        ple = Event(f"E3_placebo_{k}", "arb", t0=e3.sat0 - lag * DAY, sat0=e3.sat0 - lag * DAY, partial_week0=False)
        try:
            rp3, *_ = run_event(ple, f"E3_placebo_{k}", with_extras=False, store=S3b)
            R[f"E3_placebo_{k}"] = rp3
        except Exception as ex:  # noqa: BLE001
            R[f"E3_placebo_{k}"] = {"error": repr(ex)[:300]}
    # cross-chain control for E1 (secondary)
    try:
        d1 = pd.read_parquet(os.path.join(DATA, "panel_E1_final.parquet"))
        ecc = Event("E1_crosschain_arb", "arb", t0=e1.t0, sat0=e1.sat0)
        Sx = Store("arb", day_iso(e1.week_start(8) - 1))
        Px = pools_table(Sx, STEP0)
        tx_, cx_, _ = eligible_pairs(Sx, Px, ecc, STEP0)
        panx, *_ = assemble(ecc, Sx, Px, int(dt.datetime.fromisoformat(Sx.dates[0]).replace(
            tzinfo=dt.timezone.utc).timestamp()), pairs=(tx_, [], []))
        keepx = activity_floor(panx, ecc)
        dx = panx[panx.pair.isin(keepx)].copy()
        dx["treated"] = 0
        dx["pair"] = "arb:" + dx.pair
        dm = d1[d1.treated == 1].copy()
        dm["pair"] = "eth:" + dm.pair
        comb = pd.concat([dm, dx[[c for c in dm.columns if c in dx.columns]]], ignore_index=True)
        comb = did_sample(comb, e1)
        R["E1_crosschain_control"] = {"arb_candidate_pairs": [f"{Sx.sym_by_tid[a]}/{Sx.sym_by_tid[b]}" for a, b in tx_],
                                      "arb_control_pairs_after_floor": sorted(pname(Sx, p[4:]) for p in dx.pair.unique()),
                                      "arb_data_first_day": Sx.dates[0],
                                      "note": "Arbitrum history starts 2021-05-29, so the 180-day lookback is "
                                              "truncated for Arbitrum pairs",
                                      "Y1": ppml_safe(comb, "y1") if dx.pair.nunique() else
                                      {"note": "no Arbitrum pegged pair passes eligibility and floor"}}
    except Exception as ex:  # noqa: BLE001
        R["E1_crosschain_control"] = {"error": repr(ex)[:300]}
    R["log_E3"] = list(LOG)
    json.dump(R, open(os.path.join(DATA, "raw_E3.json"), "w"), indent=1, default=str)


def merge():
    R = {"plan_sha256": "222a752b83f634ddc7cf8e1e6383e5dc94b497d044f265cc9c1b968a6dbf349e",
         "merged_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"), "bootstrap_draws": B}
    R["power_rule"] = {}
    for k in ("E1", "E3"):
        f0, f1 = os.path.join(DATA, f"power_{k}.json"), os.path.join(DATA, f"power_{k}_restricted.json")
        if os.path.exists(f0):
            R["power_rule"][k + "_A6_definition"] = json.load(open(f0))
            R["power_rule"][k] = json.load(open(f1)) if (restrict_for("eth" if k == "E1" else "arb")
                                                         and os.path.exists(f1)) else json.load(open(f0))
    for part in ("raw_E1.json", "raw_E3.json"):
        f = os.path.join(DATA, part)
        if os.path.exists(f):
            R.update(json.load(open(f)))
    if "E3" not in R:
        R["E3"] = {"note": "Arbitrum part not run"}
    R["S5_E8_mirror"] = {"note": "not run: E8's pre-period and lookback lie inside the reserved P1A test window "
                                 "(2024-07-01 to 2026-06-28); hard rule forbids reading it."}
    from power_rule import partition_check
    import glob as _g
    for ch in ("eth", "arb"):
        ds_ = sorted(os.path.basename(f)[:10] for f in _g.glob(os.path.join(DATA, ch, "meta", "*.json")))
        if ds_:
            R[f"partition_check_{ch}"] = partition_check(ch, ds_)
    tot = 0
    for root, _, files in os.walk(DATA):
        for f in files:
            tot += os.path.getsize(os.path.join(root, f))
    R["bytes_stored_local"] = tot
    json.dump(R, open(os.path.join(RESULTS, "uniswap_awakening_raw.json"), "w"), indent=1, default=str)


def main():
    if ARGS.only == "E1":
        part_E1()
    elif ARGS.only == "E3":
        part_E3()
    else:
        merge()


if __name__ == "__main__":
    main()
