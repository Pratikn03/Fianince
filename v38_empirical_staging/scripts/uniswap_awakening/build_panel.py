"""Step 2: pair x chain x week panel and address classes (PLAN_UNISWAP s.3-5, AMENDMENTS A4-A7).

Library used by power_rule.py (pre-period only) and analyze.py (full windows). Everything is driven by an Event
config; `max_date` caps what may be read, so the pre-period-only stage cannot touch post-event days.
"""
from __future__ import annotations
import os, sys, json, glob, itertools, datetime as dt
from dataclasses import dataclass, field
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *  # noqa
import duckdb, numpy as np, pandas as pd
import warnings
warnings.filterwarnings("ignore", category=UserWarning)

DAY = 86400
WEEK = 7 * DAY


@dataclass
class Event:
    name: str
    chain: str
    t0: int                      # treatment (or pseudo) timestamp
    sat0: int                    # 00:00 UTC of the Saturday that starts week 0
    pre: tuple = (-10, -3)
    ann: tuple = (-2, -1)
    post: tuple = (0, 7)
    post_cut: int | None = None  # exclusive timestamp cap on the post period (E3: 2023-03-10)
    drop_days: tuple = ()        # whole days (ISO) dropped (E3 robustness)
    lookback_days: int = 180
    lookback_since: int | None = None   # "all history since v3 launch" robustness (timestamp)
    treated_rule: str = "pegged"
    max_date: str = "2100-01-01"  # nothing after this date is read
    partial_week0: bool = True    # week 0 starts at t0 (real events); pseudo events: False

    def week_start(self, k):
        return self.sat0 + k * WEEK

    @property
    def pre_start(self):
        return self.week_start(self.pre[0])

    @property
    def first_week(self):
        return self.pre[0]

    @property
    def last_week(self):
        return self.post[1]


def ts_of(y, m, d, H=0, M=0, S=0):
    return int(dt.datetime(y, m, d, H, M, S, tzinfo=dt.timezone.utc).timestamp())


def day_iso(ts):
    return dt.datetime.fromtimestamp(ts, dt.timezone.utc).date().isoformat()


class Store:
    """DuckDB views over the reduced daily parquet tables of one chain, capped at max_date."""

    def __init__(self, chain, max_date, min_date="2000-01-01"):
        self.chain = chain
        self.root = os.path.join(DATA, chain)
        self.con = duckdb.connect()
        self.con.execute("SET enable_progress_bar=false")
        self.con.execute("SET threads=6")
        self.con.execute("SET memory_limit='6GB'")
        tmp = os.path.join(DATA, "duckdb_tmp")
        os.makedirs(tmp, exist_ok=True)
        self.con.execute(f"SET temp_directory='{tmp}'")
        self.con.execute("SET preserve_insertion_order=false")
        self.max_date, self.min_date = max_date, min_date
        self.toks = json.load(open(os.path.join(DATA, f"tokens_{chain}.json")))
        self.addr_by_tid = {i: v[0] for i, v in enumerate(sorted(self.toks.values()))}
        self.tid_by_addr = {a: i for i, a in self.addr_by_tid.items()}
        self.sym_by_tid = {self.tid_by_addr[v[0]]: s for s, v in self.toks.items()}
        self.tid_by_sym = {s: t for t, s in self.sym_by_tid.items()}
        self.dec_by_tid = {self.tid_by_addr[v[0]]: v[1] for v in self.toks.values()}
        for t in ["blocks", "swapedges", "pairtrades", "poolev", "pooltoks", "factory", "cdcov", "touch", "pooltx"]:
            files = sorted(f for f in glob.glob(os.path.join(self.root, t, "*.parquet"))
                           if min_date <= os.path.basename(f)[:10] <= max_date)
            if not files:
                continue
            lst = ",".join(f"'{f}'" for f in files)
            self.con.execute(f"CREATE OR REPLACE VIEW {t} AS SELECT *, substr(parse_filename(filename),1,10) dte "
                             f"FROM read_parquet([{lst}], filename=true, union_by_name=true)")
        self.dates = sorted(os.path.basename(f)[:10] for f in glob.glob(os.path.join(self.root, "meta", "*.json"))
                            if min_date <= os.path.basename(f)[:10] <= max_date)
        self.con.execute("CREATE OR REPLACE TEMP TABLE BT AS SELECT blk, ts FROM blocks")

    def q(self, sql):
        return self.con.execute(sql).df()


# ---------------------------------------------------------------------------------------------------------------
def pools_table(S: Store, step0):
    """All Uniswap v3 / v2-like pools of token-set pairs with labels, tokens (tid_lo<tid_hi), fee bp, creation ts."""
    rows = []
    v3c = json.load(open(os.path.join(DATA, f"v3_candidate_pools_{S.chain}.json")))
    created = {}
    if S.chain == "eth":
        f = S.q(f"""SELECT f.address, f.t0, f.data, f.blk, b.ts FROM factory f JOIN BT b USING (blk)
                    WHERE f.address='{V3_FACTORY}' AND f.t0='{T_V3_POOLCREATED}'""")
        for _, r in f.iterrows():
            pool = "0x" + r["data"][-40:]
            created[pool] = int(r["ts"])
    else:
        for p in step0["arb_v3_pools_all"]:
            created[p["pool"]] = ("blk", p["block"])
    for pool, (a, b, fee) in v3c.items():
        ta, tb = S.tid_by_addr[a], S.tid_by_addr[b]
        rows.append({"pool": pool, "venue": f"v3_{fee}", "fee_bp": fee / 100, "tid0": ta, "tid1": tb,
                     "tlo": min(ta, tb), "thi": max(ta, tb), "created": created.get(pool)})
    # v2-like pool labels from factory PairCreated events (SushiSwap's CREATE2 hash is not used: AMENDMENTS A10)
    lab_of = {}
    if S.chain == "eth":
        T_PAIRC = topic("PairCreated(address,address,address,uint256)")
        fe = S.q(f"SELECT address, data FROM factory WHERE t0='{T_PAIRC}'")
        for _, r in fe.iterrows():
            lab_of["0x" + r["data"][26:66]] = "univ2" if r["address"] == "0x" + V2_FACTORIES["uniswap_v2"][0] else "sushi"
    pt = S.q("SELECT address, tid_a, tid_b, sum(c_a + c_b) c FROM pooltoks GROUP BY 1,2,3")
    pt = pt.sort_values("c", ascending=False).drop_duplicates("address")
    for _, r in pt.iterrows():
        a, b = S.addr_by_tid[int(r.tid_a)], S.addr_by_tid[int(r.tid_b)]
        lab = lab_of.get(r.address, "v2fork")
        if S.chain == "eth" and lab == "v2fork":
            fac, ih = V2_FACTORIES["uniswap_v2"]
            if v2_pair_address(a, b, fac, ih) == r.address:
                lab = "univ2"
        t0a, t1a = sorted([a, b])
        rows.append({"pool": r.address, "venue": lab, "fee_bp": 30.0, "tid0": S.tid_by_addr[t0a],
                     "tid1": S.tid_by_addr[t1a], "tlo": min(int(r.tid_a), int(r.tid_b)),
                     "thi": max(int(r.tid_a), int(r.tid_b)), "created": None})
    P = pd.DataFrame(rows)
    if S.chain == "arb":   # resolve creation block -> ts later lazily (only needed for eligibility)
        pass
    return P


def eligible_pairs(S: Store, P: pd.DataFrame, ev: Event, step0):
    """Treated (pegged) and control (volatile) pair lists: v3 5 bp pool created before the pre-period start."""
    syms = S.tid_by_sym
    base = {"FRAXb": "FRAX", "GRTb": "GRT"}          # second contracts of the same asset on Arbitrum (AMENDMENTS A10)
    B = lambda t: base.get(S.sym_by_tid[t], S.sym_by_tid[t])
    pre0 = ev.pre_start
    p5 = P[P.venue == "v3_500"].copy()
    if S.chain == "eth":
        p5["ok"] = p5.created.apply(lambda c: c is not None and not pd.isna(c) and c < pre0)
    else:
        # creation block on Arbitrum; compare with the block at pre-period start (first block with ts >= pre0)
        bpre = S.q(f"SELECT min(blk) b FROM BT WHERE ts >= {pre0}").b.iloc[0]
        p5["ok"] = p5.created.apply(lambda c: isinstance(c, tuple) and c[1] < bpre)
    have5 = {(int(r.tlo), int(r.thi)) for _, r in p5[p5.ok].iterrows()}
    alltid = sorted(S.sym_by_tid)
    stables = [t for t in alltid if B(t) in STABLES and B(t) not in REBASING_OR_FOT]
    treated = set()
    for a, b in itertools.combinations(sorted(stables), 2):
        if B(a) != B(b):
            treated.add((min(a, b), max(a, b)))
    pegged_all = set(treated)
    for a, b in itertools.combinations(alltid, 2):
        pr = (min(a, b), max(a, b))
        if (B(a), B(b)) in PEGGED_NONSTABLE or (B(b), B(a)) in PEGGED_NONSTABLE:
            pegged_all.add(pr)       # pairs with rebasing tokens are still "pegged" (never controls)
            if B(a) not in REBASING_OR_FOT and B(b) not in REBASING_OR_FOT:
                treated.add(pr)
    ctl_t = [t for t in alltid if B(t) in CONTROL_TOKENS]
    control = set()
    for a, b in itertools.combinations(sorted(ctl_t), 2):
        pr = (min(a, b), max(a, b))
        if pr in pegged_all or (B(a) in STABLES and B(b) in STABLES) or B(a) == B(b):
            continue
        control.add(pr)
    return sorted(treated & have5), sorted(control & have5), sorted(treated - have5)


# ---------------------------------------------------------------------------------------------------------------
def build_trades(S: Store, P: pd.DataFrame, pairs, ev: Event, t_from: int, t_to: int):
    """Unified pair trades (one row per pair x tx) in [t_from, t_to), with tx.from as trader, USD volume, flags."""
    con = S.con
    pr = pd.DataFrame(pairs, columns=["tlo", "thi"])
    con.register("PR", pr)
    con.register("POOLS", P)
    d_from, d_to = day_iso(t_from - DAY), day_iso(t_to + DAY)
    # ---- prices: WETH/USD from the USDC/WETH 5 bp pool; WBTC/WETH from the WBTC/WETH 5 bp pool
    tid = S.tid_by_sym
    def pool_of(a, b, fee):
        return v3_pool_address(S.toks[a][0], S.toks[b][0], fee)
    usdc_weth = pool_of("USDC", "WETH", 500) if "USDC" in tid else None
    wbtc_weth = pool_of("WBTC", "WETH", 500) if "WBTC" in tid else None
    con.execute(f"""CREATE OR REPLACE TEMP TABLE PX AS
        SELECT e.address, e.blk, e.li, e.px FROM poolev e
        WHERE e.kind IN ('v3swap','v3init') AND e.address IN ('{usdc_weth}','{wbtc_weth}')
          AND e.dte BETWEEN '{day_iso(t_from - 30 * DAY)}' AND '{d_to}'""")
    # adjust: price of token0 in token1 units = px * 10^(dec0-dec1)
    def adj(pool, a, b):
        t0a, t1a = sorted([S.toks[a][0], S.toks[b][0]])
        d0, d1 = S.dec_by_tid[S.tid_by_addr[t0a]], S.dec_by_tid[S.tid_by_addr[t1a]]
        return t0a, t1a, 10 ** (d0 - d1)
    u0, u1, uadj = adj(usdc_weth, "USDC", "WETH")
    w0, w1, wadj = adj(wbtc_weth, "WBTC", "WETH")
    # ETH in USD: if token0 is USDC, px*adj = WETH per USDC -> ETHUSD = 1/(px*adj)
    eth_expr = f"1.0/(px*{uadj})" if u0 == S.toks["USDC"][0] else f"px*{uadj}"
    btc_eth_expr = f"px*{wadj}" if w0 == S.toks["WBTC"][0] else f"1.0/(px*{wadj})"
    con.execute(f"""CREATE OR REPLACE TEMP TABLE ETHUSD AS SELECT blk, li, {eth_expr} p FROM PX
                    WHERE address='{usdc_weth}' ORDER BY blk, li""")
    con.execute(f"""CREATE OR REPLACE TEMP TABLE BTCETH AS SELECT blk, li, {btc_eth_expr} p FROM PX
                    WHERE address='{wbtc_weth}' ORDER BY blk, li""")
    con.execute("CREATE OR REPLACE TEMP TABLE ETHUSD_B AS SELECT blk, last(p ORDER BY li) p FROM ETHUSD GROUP BY blk")
    # fallback before the v3 5 bp pools existed: Uniswap v2 USDC/WETH and WBTC/WETH reserves (Sync)
    v2u = v2_pair_address(S.toks["USDC"][0], S.toks["WETH"][0], *V2_FACTORIES["uniswap_v2"]) if S.chain == "eth" else "none"
    v2b = v2_pair_address(S.toks["WBTC"][0], S.toks["WETH"][0], *V2_FACTORIES["uniswap_v2"]) if S.chain == "eth" else "none"
    ue = f"(r0/r1)*{1/uadj}" if u0 == S.toks["USDC"][0] else f"(r1/r0)*{uadj}"
    be = f"(r1/r0)*{wadj}" if w0 == S.toks["WBTC"][0] else f"(r0/r1)*{1/wadj}"
    con.execute(f"""CREATE OR REPLACE TEMP TABLE ETHUSD2_B AS SELECT blk, last({ue} ORDER BY li) p FROM poolev
                    WHERE address='{v2u}' AND kind='v2sync' AND dte BETWEEN '{day_iso(t_from - 30 * DAY)}' AND '{d_to}'
                    GROUP BY blk""")
    con.execute(f"""CREATE OR REPLACE TEMP TABLE BTCETH2_B AS SELECT blk, last({be} ORDER BY li) p FROM poolev
                    WHERE address='{v2b}' AND kind='v2sync' AND dte BETWEEN '{day_iso(t_from - 30 * DAY)}' AND '{d_to}'
                    GROUP BY blk""")
    con.execute("CREATE OR REPLACE TEMP TABLE BTCETH_B AS SELECT blk, last(p ORDER BY li) p FROM BTCETH GROUP BY blk")
    stables = [tid[s] for s in STABLES if s in tid]
    weth, wbtc = tid.get("WETH", -1), tid.get("WBTC", -1)
    st_list = ",".join(map(str, stables)) or "-1"

    # ---- transfer-classified trades: prefer role 'from'
    con.execute(f"""CREATE OR REPLACE TEMP TABLE TT AS
        SELECT p.blk, p.txi, p.fa, p.ta, p.to_router, p.tidA tlo, p.tidB thi, p.netA, p.netB, p.role,
               row_number() OVER (PARTITION BY p.blk, p.txi, p.tidA, p.tidB ORDER BY (p.role='from') DESC) rn
        FROM pairtrades p JOIN PR ON p.tidA=PR.tlo AND p.tidB=PR.thi
        WHERE p.dte BETWEEN '{d_from}' AND '{d_to}'""")
    con.execute("DELETE FROM TT WHERE rn > 1")
    # ---- Uniswap pool swaps of the pairs (v3 tiers, univ2, sushi)
    con.execute(f"""CREATE OR REPLACE TEMP TABLE SWP AS
        SELECT e.address pool, POOLS.venue, POOLS.fee_bp, POOLS.tid0, POOLS.tid1, POOLS.tlo, POOLS.thi, e.blk, e.txi, e.li,
               e.a0, e.a1, e.px, x.fa, x.ta, x.to_router
        FROM poolev e JOIN POOLS ON e.address=POOLS.pool JOIN PR ON POOLS.tlo=PR.tlo AND POOLS.thi=PR.thi
        LEFT JOIN pooltx x ON x.blk=e.blk AND x.txi=e.txi
        WHERE e.kind IN ('v3swap','v2swap') AND POOLS.venue IN ('v3_100','v3_500','v3_3000','v3_10000','univ2','sushi')
          AND e.dte BETWEEN '{d_from}' AND '{d_to}'""")
    # token amounts of swaps (pool inflow +), in token units
    dec_case0 = "CASE tid0 " + " ".join(f"WHEN {t} THEN {10 ** d}" for t, d in S.dec_by_tid.items()) + " END"
    dec_case1 = dec_case0.replace("tid0", "tid1")
    con.execute(f"""CREATE OR REPLACE TEMP TABLE SWP2 AS SELECT *, a0/({dec_case0})::DOUBLE x0, a1/({dec_case1})::DOUBLE x1
                    FROM SWP""")
    con.execute("""CREATE OR REPLACE TEMP TABLE SWTX AS
        SELECT blk, txi, tlo, thi, any_value(fa) fa, any_value(ta) ta, any_value(to_router) to_router,
               list(DISTINCT venue) venues,
               -- trader-side amounts in (tlo, thi): trader inflow = -pool inflow
               sum(CASE WHEN tid0=tlo THEN -x0 ELSE -x1 END) netA, sum(CASE WHEN tid0=tlo THEN -x1 ELSE -x0 END) netB,
               bool_or(venue='v3_100') touch_1bp,
               -- X: >=2 distinct Uniswap pools (v3 tiers + univ2) with opposite token0 signs
               (count(DISTINCT CASE WHEN venue<>'sushi' AND x0>0 THEN pool END) >= 1
                AND count(DISTINCT CASE WHEN venue<>'sushi' AND x0<0 THEN pool END) >= 1
                AND count(DISTINCT CASE WHEN venue<>'sushi' THEN pool END) >= 2) xflag
        FROM SWP2 GROUP BY 1,2,3,4""")
    # ---- union -> one row per (pair, tx)
    con.execute(f"""CREATE OR REPLACE TEMP TABLE TR0 AS
        SELECT coalesce(a.blk,b.blk) blk, coalesce(a.txi,b.txi) txi, coalesce(a.tlo,b.tlo) tlo, coalesce(a.thi,b.thi) thi,
               coalesce(a.fa,b.fa) fa, coalesce(a.ta,b.ta) ta, coalesce(a.to_router,b.to_router) to_router,
               CASE WHEN a.blk IS NOT NULL THEN abs(a.netA) ELSE abs(b.netA) END vA,
               CASE WHEN a.blk IS NOT NULL THEN abs(a.netB) ELSE abs(b.netB) END vB,
               (a.blk IS NOT NULL) by_transfer, (b.blk IS NOT NULL) uni_swap, coalesce(b.touch_1bp,false) touch_1bp,
               coalesce(b.xflag,false) xflag, b.venues
        FROM TT a FULL OUTER JOIN SWTX b ON a.blk=b.blk AND a.txi=b.txi AND a.tlo=b.tlo AND a.thi=b.thi""")
    # ---- USD value
    con.execute(f"""CREATE OR REPLACE TEMP TABLE TR1 AS
        SELECT t.*, bt.ts, coalesce(e.p, e2.p) ethusd, coalesce(c.p, c2.p) btceth FROM TR0 t JOIN BT bt USING (blk)
        ASOF LEFT JOIN ETHUSD_B e ON t.blk >= e.blk
        ASOF LEFT JOIN BTCETH_B c ON t.blk >= c.blk
        ASOF LEFT JOIN ETHUSD2_B e2 ON t.blk >= e2.blk
        ASOF LEFT JOIN BTCETH2_B c2 ON t.blk >= c2.blk
        WHERE bt.ts >= {t_from} AND bt.ts < {t_to}""")
    con.execute(f"""CREATE OR REPLACE TEMP TABLE TRADES AS SELECT *,
        CASE WHEN tlo IN ({st_list}) THEN vA WHEN thi IN ({st_list}) THEN vB
             WHEN tlo={weth} THEN vA*ethusd WHEN thi={weth} THEN vB*ethusd
             WHEN tlo={wbtc} THEN vA*btceth*ethusd WHEN thi={wbtc} THEN vB*btceth*ethusd ELSE NULL END usd
        FROM TR1""")
    n0 = con.execute("SELECT count(*) FROM TRADES").fetchall()[0][0]
    con.execute("DELETE FROM TRADES WHERE usd IS NOT NULL AND usd < 10")
    con.execute("DELETE FROM TRADES WHERE vA = 0 OR vB = 0")
    n1 = con.execute("SELECT count(*) FROM TRADES").fetchall()[0][0]
    return {"n_trades_raw": int(n0), "n_trades_after_min10_zero": int(n1)}


def week_expr(ev: Event, col="ts"):
    base = f"floor(({col} - {ev.sat0})/{WEEK})::INT"
    if ev.partial_week0:
        return f"(CASE WHEN {base}=0 AND {col} < {ev.t0} THEN -1 ELSE {base} END)"
    return base


def classify(S: Store, ev: Event, routers: dict, lookback_days=None, since_ts=None, swap_view="swapedges",
             restrict_m3=False):
    """Entrants and classes per (pair, address, week) for the event's weeks, using TRADES (must cover lookback)."""
    con = S.con
    lb = lookback_days or ev.lookback_days
    wk = week_expr(ev)
    con.execute(f"""CREATE OR REPLACE TEMP TABLE PTD AS
        SELECT tlo, thi, fa, (ts//{DAY})::BIGINT d, {wk} w, bool_or(uni_swap) uni, bool_and(to_router) allr,
               bool_or(xflag) x, sum(coalesce(usd,0)) usd, bool_or(touch_1bp) t1
        FROM TRADES GROUP BY 1,2,3,4,5""")
    # first trading day per (pair, addr, week) and previous trading day / previous uniswap day
    con.execute("""CREATE OR REPLACE TEMP TABLE PTD2 AS
        SELECT *, lag(d) OVER (PARTITION BY tlo, thi, fa ORDER BY d) prev_d,
               max(CASE WHEN uni THEN d END) OVER (PARTITION BY tlo, thi, fa ORDER BY d
                    ROWS BETWEEN UNBOUNDED PRECEDING AND 1 PRECEDING) prev_uni_d
        FROM PTD""")
    wmin, wmax = ev.first_week, ev.last_week
    con.execute(f"""CREATE OR REPLACE TEMP TABLE AW AS
        SELECT tlo, thi, fa, w, min(d) d_first, arg_min(prev_d, d) prev_d, arg_min(prev_uni_d, d) prev_uni_d,
               bool_and(allr) allr, bool_or(x) x, sum(usd) usd, bool_or(t1) t1
        FROM PTD2 WHERE w BETWEEN {wmin} AND {wmax} GROUP BY 1,2,3,4""")
    since_d = (since_ts // DAY) if since_ts else None
    lb_expr = f"(({ev.sat0}//{DAY}) + w*7 - {lb})"
    if since_d is not None:      # "all history since the v3 launch" robustness
        lb_expr = f"{since_d}"
    con.execute(f"""CREATE OR REPLACE TEMP TABLE AW2 AS SELECT *, ({ev.sat0}//{DAY}) + w*7 wstart_d,
        {lb_expr} lb_start_d FROM AW""")
    # DEX swaps per address in the lookback window [lb_start_d, wstart_d)
    con.execute("""CREATE OR REPLACE TEMP TABLE SWD AS
        SELECT from_address fa, (epoch(dte::DATE)//86400)::BIGINT d, sum(n) n, sum(CASE WHEN NOT is_router THEN n ELSE 0 END) nd
        FROM {swap_view} GROUP BY 1,2""".replace("{swap_view}", swap_view))
    con.execute("""CREATE OR REPLACE TEMP TABLE ENT AS SELECT * FROM AW2
                   WHERE prev_d IS NULL OR prev_d < lb_start_d""")
    con.execute("""CREATE OR REPLACE TEMP TABLE ENTS AS
        SELECT e.tlo, e.thi, e.fa, e.w, coalesce(sum(s.n),0) n_sw, coalesce(sum(s.nd),0) n_dir
        FROM ENT e LEFT JOIN SWD s ON s.fa=e.fa AND s.d >= e.lb_start_d AND s.d < e.wstart_d
        GROUP BY 1,2,3,4""")
    # "no pair transfer in any form" in the lookback (plan s.7 fallback; AMENDMENTS A15)
    con.execute("CREATE OR REPLACE TEMP TABLE ENTH AS SELECT DISTINCT fa, hash(fa) ah FROM ENT")
    con.execute("""CREATE OR REPLACE TEMP TABLE TCH AS SELECT t.ah, t.tid, (epoch(t.dte::DATE)//86400)::BIGINT d
                   FROM touch t WHERE t.ah IN (SELECT ah FROM ENTH)""")
    con.execute("""CREATE OR REPLACE TEMP TABLE ENTP AS
        SELECT e.tlo, e.thi, e.fa, e.w, count(t.ah) > 0 touched
        FROM ENT e JOIN ENTH h USING (fa)
        LEFT JOIN TCH t ON t.ah=h.ah AND (t.tid=e.tlo OR t.tid=e.thi) AND t.d >= e.lb_start_d AND t.d < e.wstart_d
        GROUP BY 1,2,3,4""")
    con.execute("""CREATE OR REPLACE TEMP TABLE CLS AS
        SELECT a.*, coalesce(s.n_sw,0) n_sw, coalesce(s.n_dir,0) n_dir, coalesce(tp.touched, false) touched,
          CASE WHEN a.prev_d IS NOT NULL AND a.prev_d >= a.wstart_d - 30 THEN 'M1'
               WHEN a.prev_d IS NOT NULL AND a.prev_d >= a.lb_start_d THEN 'M2'
               ELSE 'ENT' END grp,
          (a.prev_uni_d IS NOT NULL AND a.prev_uni_d >= a.wstart_d - 30) m1_uni
        FROM AW2 a LEFT JOIN ENTS s USING (tlo, thi, fa, w) LEFT JOIN ENTP tp USING (tlo, thi, fa, w)""")
    rflag = "NOT touched" if restrict_m3 else "TRUE"
    con.execute(f"""CREATE OR REPLACE TEMP TABLE CLS2 AS SELECT *,
          (grp='ENT' AND n_sw >= 50) m3_u,
          (grp='ENT' AND n_sw >= 50 AND n_dir >= 0.5*n_sw) m3s_u,
          (grp='ENT' AND n_sw >= 50 AND {rflag}) m3,
          (grp='ENT' AND n_sw >= 50 AND n_dir >= 0.5*n_sw AND {rflag}) m3s,
          (grp='ENT' AND n_sw < 50) m4,
          (grp='ENT' AND allr AND NOT (n_sw >= 50 AND n_dir >= 0.5*n_sw)) retail,
          (grp='ENT' AND x) xcls
        FROM CLS""")
    con.execute("""CREATE OR REPLACE TEMP TABLE CLS3 AS SELECT *,
          CASE WHEN grp='M1' THEN 'M1' WHEN grp='M2' THEN 'M2' WHEN retail THEN 'RETAIL' WHEN m3 THEN 'M3'
               WHEN m3_u THEN 'M3_UNVERIFIED' ELSE 'M4' END dcls
        FROM CLS2""")


def weekly_panel(S: Store, ev: Event, pairs_t, pairs_c, wlast=None):
    """Pair-week outcomes Y1 (+ variants), Y2, Y-all for weeks first..last."""
    con = S.con
    wk = week_expr(ev)
    weeks = list(range(ev.first_week, (ev.last_week if wlast is None else wlast) + 1))
    grid = pd.DataFrame([(a, b, w) for (a, b) in pairs_t + pairs_c for w in weeks], columns=["tlo", "thi", "w"])
    grid["treated"] = grid.apply(lambda r: (r.tlo, r.thi) in set(pairs_t), axis=1).astype(int)
    con.register("GRID", grid)
    y1 = S.q(f"""SELECT tlo, thi, w, sum(m3s::INT) y1, sum(m3::INT) y1_m3, sum(m3s_u::INT) y1_unrestricted,
                       sum(m3_u::INT) y1_m3_unrestricted, sum(m4::INT) y1_m4, sum(retail::INT) y1_retail,
                       sum(xcls::INT) y1_x, sum((grp='ENT')::INT) n_ent, sum((grp='M1')::INT) n_m1, sum((grp='M2')::INT) n_m2
                FROM CLS3 WHERE w BETWEEN {weeks[0]} AND {weeks[-1]} GROUP BY 1,2,3""")
    vol = S.q(f"""SELECT tlo, thi, {wk} w, sum(usd) vol_usd, count(*) n_trades, sum(CASE WHEN touch_1bp THEN usd ELSE 0 END) v1bp_tx
                 FROM TRADES GROUP BY 1,2,3""")
    # Y2: volume of addresses that entered as M3s at week >= first pre week
    y2 = S.q(f"""WITH M AS (SELECT tlo, thi, fa, min(w) ew FROM CLS3 WHERE m3s AND w >= {ev.first_week} GROUP BY 1,2,3)
                SELECT t.tlo, t.thi, {wk.replace('ts', 't.ts')} w, sum(t.usd) vol_m3s
                FROM TRADES t JOIN M ON t.tlo=M.tlo AND t.thi=M.thi AND t.fa=M.fa
                WHERE {wk.replace('ts', 't.ts')} >= M.ew GROUP BY 1,2,3""")
    out = grid.merge(y1, on=["tlo", "thi", "w"], how="left").merge(vol, on=["tlo", "thi", "w"], how="left") \
        .merge(y2, on=["tlo", "thi", "w"], how="left")
    for c in ["y1", "y1_m3", "y1_unrestricted", "y1_m3_unrestricted", "y1_m4", "y1_retail", "y1_x", "n_ent", "n_m1",
              "n_m2", "n_trades"]:
        out[c] = out[c].fillna(0).astype(int)
    for c in ["vol_usd", "vol_m3s", "v1bp_tx"]:
        out[c] = out[c].fillna(0.0)
    out["y2"] = np.where(out.vol_usd > 0, out.vol_m3s / out.vol_usd, np.nan)
    out["yall"] = np.log1p(out.vol_usd)
    out["pair"] = out.tlo.astype(str) + "-" + out.thi.astype(str)
    out["post"] = (out.w >= ev.post[0]).astype(int)
    out["period"] = np.select([out.w.between(*ev.pre), out.w.between(*ev.ann), out.w.between(*ev.post)],
                              ["pre", "ann", "post"], "other")
    return out


def activity_floor(panel: pd.DataFrame, ev: Event, floor=20):
    pre = panel[panel.w.between(*ev.pre)]
    ok = pre.groupby("pair").n_trades.min() >= floor
    return set(ok[ok].index)


def peg_filter(S: Store, P: pd.DataFrame, ev: Event, pairs_t, t_from, t_to):
    """Pair-weeks with any full hour > 2% from the reference peg (AMENDMENTS A6). Returns set of (pair, w)."""
    con = S.con
    out = set()
    diag = {}
    wk = week_expr(ev, "h*3600")
    yield_bearing = {"wstETH", "rETH"}
    for (a, b) in pairs_t:
        pools = P[(P.tlo == a) & (P.thi == b) & P.venue.isin(["v3_100", "v3_500", "v3_3000", "v3_10000", "univ2", "sushi"])]
        if pools.empty:
            continue
        lst = ",".join(f"'{p}'" for p in pools.pool)
        # most active pool during the event's pre-period
        cnt = S.q(f"""SELECT e.address, count(*) c FROM poolev e JOIN BT USING (blk)
                      WHERE e.address IN ({lst}) AND e.kind IN ('v3swap','v2swap')
                        AND BT.ts >= {ev.pre_start} AND BT.ts < {ev.week_start(ev.pre[1] + 1)} GROUP BY 1 ORDER BY c DESC""")
        if cnt.empty:
            continue
        pool = cnt.address.iloc[0]
        row = pools[pools.pool == pool].iloc[0]
        d0, d1 = S.dec_by_tid[int(row.tid0)], S.dec_by_tid[int(row.tid1)]
        h = S.q(f"""SELECT (BT.ts//3600) h, last(CASE WHEN e.kind IN ('v3swap','v3init') THEN e.px*{10 ** (d0 - d1)}
                                                  ELSE (e.r1/e.r0)*{10 ** (d0 - d1)} END ORDER BY e.blk, e.li) p
                   FROM poolev e JOIN BT USING (blk)
                   WHERE e.address='{pool}' AND e.kind IN ('v3swap','v3init','v2sync')
                     AND BT.ts >= {t_from - 8 * DAY} AND BT.ts < {t_to} GROUP BY 1 ORDER BY 1""")
        if h.empty:
            continue
        # forward-fill to every hour (state persists)
        hrs = pd.DataFrame({"h": np.arange(h.h.min(), h.h.max() + 1)})
        h = hrs.merge(h, on="h", how="left").ffill()
        syms = {S.sym_by_tid[a], S.sym_by_tid[b]}
        if syms & yield_bearing:
            ref = h.p.rolling(7 * 24, min_periods=24).median().shift(1)
        else:
            ref = pd.Series(1.0, index=h.index)
        dev = (h.p / ref - 1).abs()
        h["bad"] = dev > 0.02
        h["w"] = [int(np.floor((x * 3600 - ev.sat0) / WEEK)) for x in h.h]
        h = h[(h.h * 3600 >= t_from) & (h.h * 3600 < t_to)]
        bad_w = set(h[h.bad].w.unique())
        key = f"{a}-{b}"
        diag[key] = {"pool": pool, "n_bad_hours": int(h.bad.sum()), "bad_weeks": sorted(int(x) for x in bad_w)}
        for w in bad_w:
            out.add((key, int(w)))
    return out, diag
