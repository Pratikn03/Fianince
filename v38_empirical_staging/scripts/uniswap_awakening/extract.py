"""Step 1: per-day extraction of reduced tables from s3://aws-public-blockchain (anonymous, column-projected).

usage: python -I extract.py CHAIN START END [WORKERS]
  CHAIN in {eth, arb}; START/END inclusive ISO dates. Refuses any date in the reserved P1A window.

Per day writes data/uniswap/<chain>/<table>/<date>.parquet for tables:
  blocks      block, ts
  swapedges   from_address, to_address, n  (DEX swap events grouped by tx.from, tx.to)
  pairtrades  transfer-classified pair trades (see AMENDMENTS A6)
  poolev      decoded Uniswap v3 Swap/Initialize (computed pool set) and v2-like Swap/Sync (data-driven pools)
  pooltoks    v2-like pool -> (token0, token1) inferred from transfers that day
  factory     PoolCreated / PairCreated / FeeAmountEnabled from the factories
  cdcov       Curve/DODO swap events with the pool's net token in/out of the plan's token set (coverage check)
  touch       distinct (hash(address), token_id) over all Transfers of the token set (coverage fallback)
  meta        bytes read (compressed column-chunk sizes), row counts, block range
"""
import os, sys, json, time, datetime as dt
from concurrent.futures import ProcessPoolExecutor, as_completed
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *  # noqa

import pyarrow as pa, pyarrow.parquet as pq, pyarrow.fs as pafs, pyarrow.compute as pc
import duckdb, warnings
warnings.filterwarnings("ignore", category=UserWarning)

BUCKET = "aws-public-blockchain"
PREFIX = {"eth": "v1.0/eth", "arb": "v1.1/sonarx/arbitrum"}
TOKENS_FILE = os.path.join(DATA, "tokens_{}.json")


def tokens_for(chain):
    """symbol -> (address, decimals). eth from common + step0 meta; arb from tokens_arb.json (built in step 0b)."""
    return json.load(open(TOKENS_FILE.format(chain)))


def s3():
    return pafs.S3FileSystem(anonymous=True, region="us-east-2", connect_timeout=30, request_timeout=120)


def read_proj(fs, chain, table, date, cols, filt=None, counter=None):
    sel = pafs.FileSelector(f"{BUCKET}/{PREFIX[chain]}/{table}/date={date}/", allow_not_found=True)
    infos = [f for f in fs.get_file_info(sel) if f.is_file and f.path.endswith(".parquet")]
    tabs, nbytes, nfiles = [], 0, len(infos)
    for f in infos:
        for k in range(5):
            try:
                pf = pq.ParquetFile(f.path, filesystem=fs)
                md = pf.metadata
                names = set(cols)
                for i in range(md.num_row_groups):
                    rg = md.row_group(i)
                    for j in range(rg.num_columns):
                        c = rg.column(j)
                        if c.path_in_schema.split(".")[0] in names:
                            nbytes += c.total_compressed_size
                tb_ = pf.read(columns=cols)
                if counter is not None:
                    counter[0] += tb_.num_rows
                tabs.append(filt(tb_) if filt else tb_)
                del tb_
                break
            except Exception:  # noqa: BLE001
                if k == 4:
                    raise
                time.sleep(2 ** k)
    if not tabs:
        return None, 0, 0
    return pa.concat_tables(tabs, promote_options="permissive"), nbytes, nfiles


def hexint(s):
    if s is None or len(s) < 3:
        return 0
    return int(s, 16)


def s256(x):
    return x - (1 << 256) if x >> 255 else x


def process_day(chain, date):
    assert_not_reserved(dt.date.fromisoformat(date))
    outdir = os.path.join(DATA, chain)
    done_flag = os.path.join(outdir, "meta", f"{date}.json")
    if os.path.exists(done_flag):
        return date, "skip"
    t0 = time.time()
    fs = s3()
    toks = tokens_for(chain)
    sym_of = {v[0]: s for s, v in toks.items()}
    dec_of = {v[0]: v[1] for v in toks.values()}
    tok_id = {v[0]: i for i, v in enumerate(sorted(toks.values()))}
    routers = ROUTERS_MAINNET if chain == "eth" else ROUTERS_ARBITRUM
    meta = {"date": date, "chain": chain}

    # ------------------------------------------------------------------ read
    if chain == "eth":
        L, b1, n1 = read_proj(fs, chain, "logs", date,
                              ["address", "topics", "data", "block_number", "transaction_index", "log_index"])
        T, b2, n2 = read_proj(fs, chain, "transactions", date,
                              ["from_address", "to_address", "block_number", "transaction_index", "receipt_status",
                               "value"])
        Bk, b3, n3 = read_proj(fs, chain, "blocks", date, ["number", "timestamp"])
    else:
        # Arbitrum days are large: keep, per file, only rows any downstream table uses (AMENDMENTS A19)
        keep_t0 = pa.array(sorted(set(DEX_SWAP_TOPICS) | {T_V2_SYNC, T_V3_INIT, T_V3_POOLCREATED, T_V3_FEEENABLED}
                                  | CURVE_TOPICS | DODO_TOPICS))
        tokset = pa.array(sorted(tok_id.keys()))
        facs_a = pa.array([V3_FACTORY])
        def _filt(tb_):
            t0c = tb_.column("TOPIC1")
            ad = pc.utf8_lower(tb_.column("ADDRESS"))
            m = pc.or_(pc.is_in(t0c, value_set=keep_t0),
                       pc.or_(pc.and_(pc.equal(t0c, T_TRANSFER), pc.is_in(ad, value_set=tokset)),
                              pc.is_in(ad, value_set=facs_a)))
            return tb_.filter(pc.fill_null(m, False))
        cnt = [0]
        L, b1, n1 = read_proj(fs, chain, "logs", date,
                              ["ADDRESS", "TOPIC1", "TOPIC2", "TOPIC3", "TOPIC4", "DATA", "BLOCK_NUMBER",
                               "TRANSACTION_INDEX", "LOG_INDEX", "TRANSACTION_FROM", "TRANSACTION_TO", "TIMESTAMP"],
                              filt=_filt, counter=cnt)
        meta["n_logs_unfiltered"] = cnt[0]
        T, b2, n2 = read_proj(fs, chain, "transactions", date,
                              ["BLOCK_NUMBER", "TRANSACTION_INDEX", "VALUE", "STATUS"])
        Bk, b3, n3 = read_proj(fs, chain, "blocks", date, ["BLOCK_NUMBER", "TIMESTAMP"])
    meta["bytes_read"] = int(b1 + b2 + b3)
    meta["files"] = {"logs": n1, "transactions": n2, "blocks": n3}
    con = duckdb.connect()
    con.execute("SET threads=2")
    con.register("Lraw", L)
    con.register("Traw", T)
    con.register("Braw", Bk)
    if chain == "eth":
        con.execute("""CREATE TEMP TABLE L AS SELECT lower(address) address, topics[1] t0, topics[2] t1, topics[3] t2,
                       topics[4] t3, len(topics) nt, data, block_number blk, transaction_index txi, log_index li FROM Lraw""")
        con.execute("""CREATE TEMP TABLE T AS SELECT block_number blk, transaction_index txi, lower(from_address) fa,
                       lower(coalesce(to_address,'')) ta, receipt_status st, value/1e18 val FROM Traw""")
        con.execute("CREATE TEMP TABLE B AS SELECT number blk, epoch(timestamp)::BIGINT ts FROM Braw")
    else:
        con.execute("""CREATE TEMP TABLE L0 AS SELECT lower(ADDRESS) address, TOPIC1 t0, TOPIC2 t1, TOPIC3 t2, TOPIC4 t3,
                       (TOPIC1 IS NOT NULL)::INT + (TOPIC2 IS NOT NULL)::INT + (TOPIC3 IS NOT NULL)::INT
                       + (TOPIC4 IS NOT NULL)::INT nt, DATA data, BLOCK_NUMBER::BIGINT blk,
                       TRANSACTION_INDEX::BIGINT txi, LOG_INDEX::BIGINT li, lower(TRANSACTION_FROM) fa,
                       lower(coalesce(TRANSACTION_TO,'')) ta FROM Lraw""")
        con.execute("CREATE TEMP TABLE L AS SELECT address,t0,t1,t2,t3,nt,data,blk,txi,li FROM L0")
        con.execute("CREATE TEMP TABLE LBT AS SELECT DISTINCT BLOCK_NUMBER::BIGINT blk, TIMESTAMP::BIGINT ts FROM Lraw")
        con.execute("""CREATE TEMP TABLE T AS
                       SELECT t.BLOCK_NUMBER::BIGINT blk, t.TRANSACTION_INDEX::BIGINT txi, x.fa, x.ta,
                              coalesce(t.STATUS,1)::INT st, coalesce(t.VALUE,0)::DOUBLE val
                       FROM Traw t JOIN (SELECT DISTINCT blk, txi, fa, ta FROM L0) x
                       ON t.BLOCK_NUMBER::BIGINT = x.blk AND t.TRANSACTION_INDEX::BIGINT = x.txi""")
        con.execute("CREATE TEMP TABLE B AS SELECT BLOCK_NUMBER::BIGINT blk, TIMESTAMP::BIGINT ts FROM Braw")
    del L, T, Bk
    meta["n_logs"] = con.execute("SELECT count(*) FROM L").fetchall()[0][0]
    meta["n_tx"] = con.execute("SELECT count(*) FROM T").fetchall()[0][0]
    bmin, bmax, bcnt = con.execute("SELECT min(blk), max(blk), count(DISTINCT blk) FROM B").fetchall()[0]
    meta.update({"blk_min": bmin, "blk_max": bmax, "blk_count": bcnt})
    lmin, lmax = con.execute("SELECT min(blk), max(blk) FROM L").fetchall()[0]
    meta.update({"logs_blk_min": lmin, "logs_blk_max": lmax})

    def write(name, rel_sql):
        d = os.path.join(outdir, name)
        os.makedirs(d, exist_ok=True)
        tb = con.execute(rel_sql).to_arrow_table()
        if hasattr(tb, "read_all"):
            tb = tb.read_all()
        pq.write_table(tb, os.path.join(d, f"{date}.parquet"), compression="zstd")
        meta[f"rows_{name}"] = tb.num_rows
        return tb

    if chain == "eth":
        write("blocks", "SELECT blk, ts FROM B ORDER BY blk")

    # ------------------------------------------------------------------ DEX swap events by (tx.from, tx.to)
    sw = pa.table({"t0": list(DEX_SWAP_TOPICS.keys()), "kind": list(DEX_SWAP_TOPICS.values())})
    con.register("SW", sw)
    rt = pa.table({"r": list(routers.keys())})
    con.register("RT", rt)
    write("swapedges", """SELECT T.fa from_address, T.ta to_address, (T.ta IN (SELECT r FROM RT)) is_router,
                          count(*)::INT n FROM L JOIN SW USING (t0) JOIN T USING (blk, txi)
                          GROUP BY 1,2,3""")

    # ------------------------------------------------------------------ transfers of the token set
    tk = pa.table({"address": list(tok_id.keys()), "tid": list(tok_id.values()),
                   "dec": [dec_of[a] for a in tok_id.keys()]})
    con.register("TK", tk)
    tr = con.execute(f"""SELECT L.blk, L.txi, L.li, TK.tid, TK.dec, '0x'||substr(L.t1,27) fr, '0x'||substr(L.t2,27) tt,
                         L.data FROM L JOIN TK USING (address) WHERE L.t0='{T_TRANSFER}' AND L.nt=3""").to_arrow_table()
    if hasattr(tr, "read_all"):
        tr = tr.read_all()
    vals = [hexint(x) for x in tr.column("data").to_pylist()]
    decs = tr.column("dec").to_pylist()
    tr = tr.drop(["data", "dec"]).append_column("v", pa.array([v / 10 ** d for v, d in zip(vals, decs)],
                                                                pa.float64()))
    del vals
    con.register("TR", tr)
    meta["n_transfers"] = tr.num_rows
    write("touch", """SELECT DISTINCT hash(a) ah, tid FROM (SELECT fr a, tid FROM TR UNION ALL SELECT tt a, tid FROM TR)""")

    # relevant transactions: >=2 distinct tokens, or >=1 token and native ETH value (ETH merged into WETH)
    weth = toks["WETH"][0]
    wid = tok_id[weth]
    con.execute("""CREATE TEMP TABLE RTX AS SELECT TR.blk, TR.txi FROM TR JOIN T USING (blk, txi)
                   GROUP BY 1,2 HAVING count(DISTINCT tid) >= 2 OR (count(*) >= 1 AND max(T.val) > 0)""")
    # flows per entity in {tx.from, tx.to}
    con.execute(f"""CREATE TEMP TABLE FL AS
        WITH E AS (SELECT T.blk, T.txi, T.fa, T.ta, T.val FROM T JOIN RTX USING (blk, txi)),
        X AS (
          SELECT E.blk, E.txi, 'from' role, E.fa ent, TR.tid, (CASE WHEN TR.tt=E.fa THEN TR.v ELSE 0 END)
                 - (CASE WHEN TR.fr=E.fa THEN TR.v ELSE 0 END) d, TR.v g
          FROM E JOIN TR USING (blk, txi) WHERE TR.tt=E.fa OR TR.fr=E.fa
          UNION ALL
          SELECT E.blk, E.txi, 'to', E.ta, TR.tid, (CASE WHEN TR.tt=E.ta THEN TR.v ELSE 0 END)
                 - (CASE WHEN TR.fr=E.ta THEN TR.v ELSE 0 END), TR.v
          FROM E JOIN TR USING (blk, txi) WHERE (TR.tt=E.ta OR TR.fr=E.ta) AND E.ta <> E.fa AND E.ta <> ''
          UNION ALL
          SELECT blk, txi, 'from', fa, {wid}, -val, val FROM E WHERE val > 0
          UNION ALL
          SELECT blk, txi, 'to', ta, {wid}, val, val FROM E WHERE val > 0 AND ta <> '' AND ta <> fa
        )
        SELECT blk, txi, role, ent, tid, sum(d) net, sum(g) gross FROM X GROUP BY 1,2,3,4,5
        HAVING abs(sum(d)) > 1e-9 * sum(g)""")
    write("pairtrades", """SELECT a.blk, a.txi, a.role, a.ent, T.fa, T.ta, (T.ta IN (SELECT r FROM RT)) to_router,
                           a.tid tidA, b.tid tidB, a.net netA, b.net netB
                           FROM FL a JOIN FL b ON a.blk=b.blk AND a.txi=b.txi AND a.role=b.role AND a.tid<b.tid
                           JOIN T ON T.blk=a.blk AND T.txi=a.txi
                           WHERE sign(a.net) <> sign(b.net)""")

    # ------------------------------------------------------------------ pool events
    v3set = json.load(open(os.path.join(DATA, f"v3_candidate_pools_{chain}.json")))
    con.register("V3", pa.table({"address": list(v3set.keys())}))
    # v2-like pools: emitters of v2 Swap/Sync that moved exactly two tokens of the set today
    con.execute(f"""CREATE TEMP TABLE V2E AS SELECT DISTINCT address FROM L WHERE t0 IN ('{T_V2_SWAP}','{T_V2_SYNC}')""")
    con.execute("""CREATE TEMP TABLE V2T AS
        SELECT p, tid, count(*) c FROM (SELECT fr p, tid FROM TR UNION ALL SELECT tt p, tid FROM TR) x
        WHERE p IN (SELECT address FROM V2E) GROUP BY 1,2""")
    con.execute("""CREATE TEMP TABLE V2P AS SELECT p address, list(tid ORDER BY c DESC) tids, list(c ORDER BY c DESC) cs
                   FROM V2T WHERE c >= 2 GROUP BY 1 HAVING count(*) >= 2""")
    write("pooltoks", "SELECT address, tids[1] tid_a, tids[2] tid_b, cs[1] c_a, cs[2] c_b, len(tids) ntok FROM V2P")
    pe = con.execute(f"""SELECT address, t0, t1, t2, data, blk, txi, li FROM L
        WHERE (address IN (SELECT address FROM V3) AND t0 IN ('{T_V3_SWAP}','{T_V3_INIT}'))
           OR (address IN (SELECT address FROM V2P) AND t0 IN ('{T_V2_SWAP}','{T_V2_SYNC}'))""").to_arrow_table()
    if hasattr(pe, "read_all"):
        pe = pe.read_all()
    rows = {"address": [], "kind": [], "blk": [], "txi": [], "li": [], "a0": [], "a1": [], "px": [], "r0": [], "r1": [],
            "sender": [], "recipient": []}
    for a, t0_, t1_, t2_, d, b, ti, li in zip(*[pe.column(c).to_pylist() for c in
                                                 ["address", "t0", "t1", "t2", "data", "blk", "txi", "li"]]):
        h = d[2:]
        w = [int(h[64 * k:64 * k + 64], 16) for k in range(len(h) // 64)]
        a0 = a1 = px = r0 = r1 = None
        snd = rcp = None
        if t0_ == T_V3_SWAP:
            kind = "v3swap"
            a0, a1 = float(s256(w[0])), float(s256(w[1]))
            px = (w[2] / 2 ** 96) ** 2          # raw token1/token0
            snd, rcp = "0x" + t1_[-40:], "0x" + t2_[-40:]
        elif t0_ == T_V3_INIT:
            kind = "v3init"
            px = (w[0] / 2 ** 96) ** 2
        elif t0_ == T_V2_SWAP:
            kind = "v2swap"
            a0, a1 = float(w[0] - w[2]), float(w[1] - w[3])   # pool inflow (+) of token0/token1 (raw units)
            snd, rcp = "0x" + t1_[-40:], "0x" + t2_[-40:]
        else:
            kind = "v2sync"
            r0, r1 = float(w[0]), float(w[1])
        for k_, v_ in zip(rows.keys(), [a, kind, b, ti, li, a0, a1, px, r0, r1, snd, rcp]):
            rows[k_].append(v_)
    d = os.path.join(outdir, "poolev")
    os.makedirs(d, exist_ok=True)
    pq.write_table(pa.table(rows, schema=pa.schema([("address", pa.string()), ("kind", pa.string()),
                                                    ("blk", pa.int64()), ("txi", pa.int64()), ("li", pa.int64()),
                                                    ("a0", pa.float64()), ("a1", pa.float64()), ("px", pa.float64()),
                                                    ("r0", pa.float64()), ("r1", pa.float64()),
                                                    ("sender", pa.string()), ("recipient", pa.string())])),
                   os.path.join(d, f"{date}.parquet"), compression="zstd")
    meta["rows_poolev"] = len(rows["kind"])

    # transaction senders/recipients for every pool-event or Curve/DODO-event transaction
    con.register("CD0", pa.table({"t0": list(CURVE_TOPICS | DODO_TOPICS)}))
    write("pooltx", f"""SELECT DISTINCT T.blk, T.txi, T.fa, T.ta, (T.ta IN (SELECT r FROM RT)) to_router FROM T JOIN
        (SELECT DISTINCT blk, txi FROM L
          WHERE (address IN (SELECT address FROM V3) AND t0 IN ('{T_V3_SWAP}','{T_V3_INIT}'))
             OR (address IN (SELECT address FROM V2P) AND t0 IN ('{T_V2_SWAP}','{T_V2_SYNC}'))
             OR t0 IN (SELECT t0 FROM CD0)) x USING (blk, txi)""")

    # ------------------------------------------------------------------ factory events
    facs = [V3_FACTORY] + (["0x" + f for f, _ in V2_FACTORIES.values()] if chain == "eth" else [])
    con.register("FAC", pa.table({"address": facs}))
    write("factory", "SELECT address, t0, t1, t2, t3, data, blk, txi, li FROM L WHERE address IN (SELECT address FROM FAC)")

    # ------------------------------------------------------------------ Curve / DODO events with pool net flows
    cd = pa.table({"t0": list(CURVE_TOPICS | DODO_TOPICS)})
    con.register("CD", cd)
    write("cdcov", """WITH E AS (SELECT DISTINCT L.address pool, L.blk, L.txi, L.t0 FROM L JOIN CD USING (t0)),
        F AS (SELECT E.pool, E.blk, E.txi, E.t0, TR.tid,
                     sum(CASE WHEN TR.tt=E.pool THEN TR.v ELSE 0 END) - sum(CASE WHEN TR.fr=E.pool THEN TR.v ELSE 0 END) net
              FROM E JOIN TR ON TR.blk=E.blk AND TR.txi=E.txi AND (TR.tt=E.pool OR TR.fr=E.pool)
              GROUP BY 1,2,3,4,5)
        SELECT E.pool, E.blk, E.txi, E.t0, list(F.tid ORDER BY F.tid) FILTER (WHERE F.tid IS NOT NULL) tids,
               list(F.net ORDER BY F.tid) FILTER (WHERE F.tid IS NOT NULL) nets
        FROM E LEFT JOIN F USING (pool, blk, txi, t0) GROUP BY 1,2,3,4""")

    if chain == "arb":   # Arbitrum has ~10^5 blocks/day: keep timestamps only for blocks used downstream
        write("blocks", """SELECT DISTINCT blk, ts FROM LBT WHERE blk IN (
            SELECT blk FROM read_parquet('""" + os.path.join(outdir, "pairtrades", f"{date}.parquet") + """')
            UNION SELECT blk FROM read_parquet('""" + os.path.join(outdir, "poolev", f"{date}.parquet") + """')
            UNION SELECT blk FROM read_parquet('""" + os.path.join(outdir, "pooltx", f"{date}.parquet") + """')
            UNION SELECT blk FROM read_parquet('""" + os.path.join(outdir, "factory", f"{date}.parquet") + """'))
            ORDER BY blk""")
    meta["secs"] = round(time.time() - t0, 1)
    os.makedirs(os.path.join(outdir, "meta"), exist_ok=True)
    json.dump(meta, open(done_flag, "w"))
    return date, meta


def main():
    chain, start, end = sys.argv[1], sys.argv[2], sys.argv[3]
    workers = int(sys.argv[4]) if len(sys.argv) > 4 else 5
    d0, d1 = dt.date.fromisoformat(start), dt.date.fromisoformat(end)
    dates = [(d0 + dt.timedelta(days=k)).isoformat() for k in range((d1 - d0).days + 1)]
    for x in dates:
        assert_not_reserved(dt.date.fromisoformat(x))
    with ProcessPoolExecutor(workers) as ex:
        futs = {ex.submit(process_day, chain, x): x for x in dates}
        for f in as_completed(futs):
            x = futs[f]
            try:
                d, m = f.result()
                if m == "skip":
                    continue
                print(d, "ok", m["secs"], "s", round(m["bytes_read"] / 1e6), "MB", "pt", m.get("rows_pairtrades"),
                      "pe", m.get("rows_poolev"), flush=True)
            except Exception as e:  # noqa: BLE001
                print(x, "FAILED", repr(e)[:300], flush=True)


if __name__ == "__main__":
    main()
