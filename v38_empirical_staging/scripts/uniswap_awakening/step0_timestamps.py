"""Step 0 (no outcome data): treatment timestamps and pool/pair creation metadata from public JSON-RPC.

Reads only: factory FeeAmountEnabled / PoolCreated (v3) and PairCreated (v2, Sushi) events filtered to the plan's
token set, block timestamps, and token symbol()/decimals()/l1Address() (contract metadata). Writes
data/uniswap/step0.json.
"""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *  # noqa

OUT = os.path.join(DATA, "step0.json")
T_PAIRCREATED = topic("PairCreated(address,address,address,uint256)")


def get_logs_chunked(chain, address, topics, start, end, chunk):
    out, b = [], start
    while b <= end:
        e = min(end, b + chunk - 1)
        try:
            res = rpc(chain, "eth_getLogs", [{"address": address, "topics": topics,
                                              "fromBlock": hex(b), "toBlock": hex(e)}], retries=3)
        except Exception as ex:  # noqa: BLE001
            if chunk > 1000:
                chunk //= 4
                print("  shrinking chunk to", chunk, str(ex)[:120], flush=True)
                continue
            raise
        out += res
        b = e + 1
    return out


def pad_addr(a):
    return "0x" + a[2:].lower().rjust(64, "0")


def call(chain, to, data):
    try:
        return rpc(chain, "eth_call", [{"to": to, "data": data}, "latest"], retries=3)
    except Exception:  # noqa: BLE001
        return None


def dec_string(h):
    if not h or h == "0x":
        return None
    b = bytes.fromhex(h[2:])
    try:
        if len(b) >= 96:
            ln = int.from_bytes(b[32:64], "big")
            return b[64:64 + ln].decode("utf-8", "replace")
        return b.rstrip(b"\x00").decode("utf-8", "replace")
    except Exception:  # noqa: BLE001
        return None


def token_meta(chain, addr):
    sym = dec_string(call(chain, addr, "0x95d89b41"))
    d = call(chain, addr, "0x313ce567")
    l1 = call(chain, addr, "0xc2eeeebd") if chain == "arb" else None   # l1Address()
    return {"symbol": sym, "decimals": int(d, 16) if d and d != "0x" else None,
            "l1Address": ("0x" + l1[-40:]) if l1 and len(l1) >= 66 else None}


def find_block_by_time(chain, ts_target, lo, hi):
    while lo < hi:
        mid = (lo + hi) // 2
        if block_ts(chain, mid) < ts_target:
            lo = mid + 1
        else:
            hi = mid
    return lo


def main():
    res = {}
    # ---- E1: verify FeeAmountEnabled(100,1) at block 13604706
    logs = rpc("eth", "eth_getLogs", [{"address": V3_FACTORY, "topics": [T_V3_FEEENABLED],
                                       "fromBlock": hex(E1_BLOCK), "toBlock": hex(E1_BLOCK)}])
    e1 = []
    for lg in logs:
        fee = int(lg["topics"][1], 16)
        ts_ = int(lg["topics"][2], 16)
        e1.append({"fee": fee, "tickSpacing": ts_, "block": int(lg["blockNumber"], 16), "tx": lg["transactionHash"],
                   "logIndex": int(lg["logIndex"], 16)})
    res["E1_FeeAmountEnabled"] = e1
    res["E1_block_ts"] = utc(block_ts("eth", E1_BLOCK))
    print("E1", e1, res["E1_block_ts"], flush=True)

    # ---- v3 factory deployment: constructor FeeAmountEnabled events (drpc free tier allows <=100-block ranges)
    dep = rpc("eth", "eth_getLogs", [{"address": V3_FACTORY, "topics": [T_V3_FEEENABLED],
                                      "fromBlock": hex(12369600), "toBlock": hex(12369699)}])
    res["mainnet_factory_FeeAmountEnabled_constructor"] = [
        {"fee": int(l["topics"][1], 16), "tickSpacing": int(l["topics"][2], 16), "block": int(l["blockNumber"], 16),
         "tx": l["transactionHash"]} for l in dep]
    dep_block = min(int(l["blockNumber"], 16) for l in dep)
    res["mainnet_v3_factory_first_event_block"] = dep_block
    res["mainnet_v3_factory_first_event_ts"] = utc(block_ts("eth", dep_block))
    print("v3 deploy", res["mainnet_factory_FeeAmountEnabled_constructor"], res["mainnet_v3_factory_first_event_ts"],
          flush=True)
    # mainnet PoolCreated / PairCreated are read from the AWS logs (pre-event dates) in extract.py: AMENDMENTS A2.
    res["mainnet_token_meta"] = {s: token_meta("eth", a) for s, a in MAINNET_TOKENS.items()}
    print("mainnet token meta", res["mainnet_token_meta"], flush=True)

    # ---- Arbitrum: FeeAmountEnabled events (E3 L2 activation)
    head_arb = int(rpc("arb", "eth_blockNumber", []), 16)
    arb_fee = get_logs_chunked("arb", V3_FACTORY, [T_V3_FEEENABLED], 0, 80_000_000, 10_000_000)
    res["arb_FeeAmountEnabled"] = []
    for l in arb_fee:
        b = int(l["blockNumber"], 16)
        res["arb_FeeAmountEnabled"].append({"fee": int(l["topics"][1], 16), "tickSpacing": int(l["topics"][2], 16),
                                            "block": b, "ts": utc(block_ts("arb", b)), "tx": l["transactionHash"]})
    print("arb FeeAmountEnabled", res["arb_FeeAmountEnabled"], flush=True)
    # ---- Arbitrum PoolCreated (all, up to E3 + 2 months), then token metadata incl. l1Address()
    arb_pc = get_logs_chunked("arb", V3_FACTORY, [T_V3_POOLCREATED], 0, 80_000_000, 10_000_000)
    apools = []
    for l in arb_pc:
        apools.append({"token0": "0x" + l["topics"][1][-40:], "token1": "0x" + l["topics"][2][-40:],
                       "fee": int(l["topics"][3], 16), "pool": "0x" + l["data"][-40:],
                       "block": int(l["blockNumber"], 16)})
    res["arb_v3_pools_all"] = apools
    print("arb pools", len(apools), flush=True)
    json.dump(res, open(OUT, "w"), indent=1)

    # tokens on Arbitrum whose l1Address() is in the mainnet plan list
    mainnet_rev = {a: s for s, a in MAINNET_TOKENS.items()}
    arb_tokens = sorted({p["token0"] for p in apools} | {p["token1"] for p in apools})
    want = {x.lower() for x in MAINNET_TOKENS} | {"usdc.e", "usdt0", "weth", "wbtc"}
    meta = {}
    for i, t in enumerate(arb_tokens):
        sym = dec_string(call("arb", t, "0x95d89b41"))
        if sym is None or sym.strip().lower() not in want:
            continue
        meta[t] = token_meta("arb", t)
        if i % 200 == 0:
            print("  arb token", i, len(arb_tokens), flush=True)
    res["arb_token_meta"] = meta
    res["arb_token_l1_match"] = {t: mainnet_rev[m["l1Address"].lower()] for t, m in meta.items()
                                 if m.get("l1Address") and m["l1Address"].lower() in mainnet_rev}
    json.dump(res, open(OUT, "w"), indent=1)
    print("done", flush=True)


if __name__ == "__main__":
    main()
