"""Shared constants and helpers for the Uniswap fee-tier awakening test (PLAN_UNISWAP.md).

No outcome data are read here. Pure-python Keccak-256 (validated against known event topics at import),
anonymous S3 access to s3://aws-public-blockchain, and a polite JSON-RPC client.
"""
from __future__ import annotations
import json, os, time, urllib.request, datetime as dt

HERE = os.path.dirname(os.path.abspath(__file__))
STAGING = os.path.abspath(os.path.join(HERE, "..", ".."))
DATA = os.path.join(STAGING, "data", "uniswap")
RESULTS = os.path.join(STAGING, "results")
os.makedirs(DATA, exist_ok=True)

# ---------------------------------------------------------------- keccak-256 (original Keccak padding 0x01)
_RC = [0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000, 0x000000000000808B,
       0x0000000080000001, 0x8000000080008081, 0x8000000000008009, 0x000000000000008A, 0x0000000000000088,
       0x0000000080008009, 0x000000008000000A, 0x000000008000808B, 0x800000000000008B, 0x8000000000008089,
       0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
       0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]
_ROT = [[0, 36, 3, 41, 18], [1, 44, 10, 45, 2], [62, 6, 43, 15, 61], [28, 55, 25, 21, 56], [27, 20, 39, 8, 14]]
_M = (1 << 64) - 1


def _rol(x, n):
    n %= 64
    return ((x << n) | (x >> (64 - n))) & _M if n else x


def _f(A):
    for rc in _RC:
        C = [A[x][0] ^ A[x][1] ^ A[x][2] ^ A[x][3] ^ A[x][4] for x in range(5)]
        D = [C[(x - 1) % 5] ^ _rol(C[(x + 1) % 5], 1) for x in range(5)]
        A = [[A[x][y] ^ D[x] for y in range(5)] for x in range(5)]
        B = [[0] * 5 for _ in range(5)]
        for x in range(5):
            for y in range(5):
                B[y][(2 * x + 3 * y) % 5] = _rol(A[x][y], _ROT[x][y])
        A = [[B[x][y] ^ ((~B[(x + 1) % 5][y]) & B[(x + 2) % 5][y]) for y in range(5)] for x in range(5)]
        A[0][0] ^= rc
    return A


def keccak256(data: bytes) -> bytes:
    rate = 136
    msg = bytearray(data) + b"\x01"
    while len(msg) % rate:
        msg += b"\x00"
    msg[-1] |= 0x80
    A = [[0] * 5 for _ in range(5)]
    for off in range(0, len(msg), rate):
        blk = msg[off:off + rate]
        for i in range(rate // 8):
            x, y = i % 5, i // 5
            A[x][y] ^= int.from_bytes(blk[8 * i:8 * i + 8], "little")
        A = _f(A)
    out = b""
    for i in range(4):
        x, y = i % 5, i // 5
        out += A[x][y].to_bytes(8, "little")
    return out


def topic(sig: str) -> str:
    return "0x" + keccak256(sig.encode()).hex()


assert topic("Transfer(address,address,uint256)") == \
    "0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef", "keccak self-test failed"
assert topic("Swap(address,address,int256,int256,uint160,uint128,int24)") == \
    "0xc42079f94a6350d7e6235f29174924f928cc2ac818eb64fed8004e115fbcca67", "keccak self-test failed"

# ---------------------------------------------------------------- event signatures
T_TRANSFER = topic("Transfer(address,address,uint256)")
T_V3_SWAP = topic("Swap(address,address,int256,int256,uint160,uint128,int24)")
T_V3_INIT = topic("Initialize(uint160,int24)")
T_V3_POOLCREATED = topic("PoolCreated(address,address,uint24,int24,address)")
T_V3_FEEENABLED = topic("FeeAmountEnabled(uint24,int24)")
T_V2_SWAP = topic("Swap(address,uint256,uint256,uint256,uint256,address)")
T_V2_SYNC = topic("Sync(uint112,uint112)")
T_WETH_DEPOSIT = topic("Deposit(address,uint256)")
T_WETH_WITHDRAWAL = topic("Withdrawal(address,uint256)")
# DEX swap events used to count "DEX swaps" for the M3/M4 split (fixed in AMENDMENTS.md before any read)
DEX_SWAP_SIGS = {
    "univ2_like_swap": "Swap(address,uint256,uint256,uint256,uint256,address)",   # Uniswap v2, SushiSwap and forks
    "univ3_swap": "Swap(address,address,int256,int256,uint160,uint128,int24)",
    "curve_exchange": "TokenExchange(address,int128,uint256,int128,uint256)",
    "curve_exchange_underlying": "TokenExchangeUnderlying(address,int128,uint256,int128,uint256)",
    "curve_v2_exchange": "TokenExchange(address,uint256,uint256,uint256,uint256)",
    "balancer_v1_swap": "LOG_SWAP(address,address,address,uint256,uint256)",
    "balancer_v2_swap": "Swap(bytes32,address,address,uint256,uint256)",
    "dodo_v1_sell_base": "SellBaseToken(address,uint256,uint256)",
    "dodo_v1_buy_base": "BuyBaseToken(address,uint256,uint256)",
    "dodo_v2_swap": "DODOSwap(address,address,uint256,uint256,address,address)",
    "bancor_conversion": "Conversion(address,address,address,uint256,uint256,int256)",
    "kyber_dmm_swap": "Swap(address,address,uint256,uint256,uint256,uint256,address,uint256)",
}
DEX_SWAP_TOPICS = {topic(s): k for k, s in DEX_SWAP_SIGS.items()}
CURVE_TOPICS = {topic(DEX_SWAP_SIGS[k]) for k in ("curve_exchange", "curve_exchange_underlying", "curve_v2_exchange")}
DODO_TOPICS = {topic(DEX_SWAP_SIGS[k]) for k in ("dodo_v1_sell_base", "dodo_v1_buy_base", "dodo_v2_swap")}

# ---------------------------------------------------------------- chain constants
V3_FACTORY = "0x1f98431c8ad98523631ae4a59f267346ea31f984"   # same address on mainnet and Arbitrum
V3_INIT_CODE_HASH = "e34f199b19b2b4f47f68442619d555527d244f78a3297ea89325f843f87b8b54"
V2_FACTORIES = {  # (factory, init code hash) mainnet; pools derived by CREATE2
    "uniswap_v2": ("5c69bee701ef814a2b6a3edd4b1652cb9cc5aa6f",
                   "96e8ac4277198ff8b6f785478aa9a39f403cb768dd02cbee326c3e7da348845f"),
    "sushiswap": ("c0aee478e3658e2610c5f7a4a2e1777ce9e4f2ac",
                  "e18a34eb0e04b04f7a0ac29a6e80748dca96319b42c520b9a0c0ff17ac0b85b9"),
}
E1_BLOCK = 13604706
E1_TS = dt.datetime(2021, 11, 13, 1, 15, 41, tzinfo=dt.timezone.utc)

MAINNET_TOKENS = {  # symbol -> address (lowercase). Verified on-chain (symbol/decimals) in step 0.
    "USDC": "0xa0b86991c6218b36c1d19d4a2e9eb0ce3606eb48", "USDT": "0xdac17f958d2ee523a2206206994597c13d831ec7",
    "DAI": "0x6b175474e89094c44da98b954eedeac495271d0f", "FRAX": "0x853d955acef822db058eb8505911ed77f175b99e",
    "LUSD": "0x5f98805a4e8be255a32880fdec7f6728c6568ba0", "TUSD": "0x0000000000085d4780b73119b644ae5ecd22b376",
    "USDP": "0x8e870d67f660d95d5be530380d0ec0bd388289e1", "GUSD": "0x056fd409e1d7a124bd7017459dfea2f387b6d5cd",
    "BUSD": "0x4fabb145d64652a948d72533023f6e7a623c7c53", "sUSD": "0x57ab1ec28d129707052df4df418d58a2d46d5f51",
    "WETH": "0xc02aaa39b223fe8d0a0e5c4f27ead9083c756cc2", "stETH": "0xae7ab96520de3a18e5e111b5eaab095312d7fe84",
    "wstETH": "0x7f39c581f595b53c5cb19bd0b3f8da6c935e2ca0", "rETH": "0xae78736cd615f374d3085123a210448e74fc6393",
    "sETH2": "0xfe2e637202056d30016725477c5da089ab0a043b", "WBTC": "0x2260fac5e5542a773aa44fbcfedf7c193bc2c599",
    "renBTC": "0xeb4c2781e4eba804ce9a9803c67d0893436bb27d", "sBTC": "0xfe18be6b3bd88a2d2a7f928d00292e7a9963cfc6",
    "LINK": "0x514910771af9ca656af840dff83e8264ecf986ca", "UNI": "0x1f9840a85d5af5bf1d1762f925bdaddc4201f984",
    "MATIC": "0x7d1afa7b718fb893db30a3abc0cfc608aacfebb0", "AAVE": "0x7fc66500c84a76ad7e9c93437bfc5ac33e2ddae9",
    "MKR": "0x9f8f72aa9304c8b593d555f12ef6589cc3a579a2", "CRV": "0xd533a949740bb3306d119cc777fa900ba034cd52",
    "SNX": "0xc011a73ee8576fb46f5e1c5751ca3b9fe0af2a6f", "COMP": "0xc00e94cb662c3520282e6f5717214004a7f26888",
    "YFI": "0x0bc529c00c6401aef6d220be8c6ea1667f6ad93e", "SUSHI": "0x6b3595068778dd592e39a122f4f5a5cf09c90fe2",
    "LDO": "0x5a98fcbea516cf06857215779fd812ca3bef1b32", "GRT": "0xc944e90c64b2c07662a292be6244bdf05cda44a7",
    "1INCH": "0x111111111117dc0aa78b770fa6a738034120c302", "BAL": "0xba100000625a3754423978a60c9317c58a424e3d",
    "ENS": "0xc18360217d8f7ab5e7c516566761ea12ce7f9d72",
}
STABLES = ["USDC", "USDT", "DAI", "FRAX", "LUSD", "TUSD", "USDP", "GUSD", "BUSD", "sUSD"]
PEGGED_NONSTABLE = [("WETH", "stETH"), ("WETH", "wstETH"), ("WETH", "rETH"), ("WETH", "sETH2"),
                    ("WBTC", "renBTC"), ("WBTC", "sBTC")]
CONTROL_TOKENS = ["WETH", "WBTC", "USDC", "USDT", "DAI", "LINK", "UNI", "MATIC", "AAVE", "MKR", "CRV", "SNX",
                  "COMP", "YFI", "SUSHI", "LDO", "GRT", "1INCH", "BAL", "ENS"]
REBASING_OR_FOT = {"stETH"}   # plan s.8: rebasing (Lido docs); excluded

# Router / aggregator / settlement contracts (lowercase). Plan s.4 list + 2021-era mainnet routers (AMENDMENTS A4).
ROUTERS_MAINNET = {
    "0x7a250d5630b4cf539739df2c5dacb4c659f2488d": "UNISWAP_V2_ROUTER02",
    "0xf164fc0ec4e93095b804a4795bbe1e041497b92a": "UNISWAP_V2_ROUTER01",
    "0xe592427a0aece92de3edee1f18e0157c05861564": "UNISWAP_V3_SWAPROUTER",
    "0x68b3465833fb72a70ecdf485e0e4c7bd8665fc45": "UNISWAP_SWAPROUTER02",
    "0xef1c6e67703c7bd7107eed8303fbe6ec2554bf6b": "UNISWAP_UNIVERSAL_ROUTER_OLD",
    "0x3fc91a3afd70395cd496c647d5a6cc9d4b2b7fad": "UNISWAP_UNIVERSAL_ROUTER",
    "0x11111254369792b2ca5d084ab5eea397ca8fa48b": "1INCH_V1",
    "0x111111125434b319222cdbf8c261674adb56f3ae": "1INCH_V2",
    "0x11111112542d85b3ef69ae05771c2dccff4faa26": "1INCH_V3",
    "0x1111111254fb6c44bac0bed2854e76f90643097d": "1INCH_V4",
    "0x1111111254eeb25477b68fb85ed929f73a960582": "1INCH_V5",
    "0x111111125421ca6dc452d289314280a0f8842a65": "1INCH_V6",
    "0xdef1c0ded9bec7f1a1670819833240f027b25eff": "0X_EXCHANGE_PROXY",
    "0x1bd435f3c054b6e901b7b108a0ab7617c808677b": "PARASWAP_AUGUSTUS_V4",
    "0xdef171fe48cf0115b1d80b88dc8eab59176fee57": "PARASWAP_AUGUSTUS_V5",
    "0x6a000f20005980200259b80c5102003040001068": "PARASWAP_AUGUSTUS_V6",
    "0x9008d19f58aabd9ed0d60971565aa8510560ab41": "COW_GPV2SETTLEMENT",
    "0xa669e7a0d4b3e4fa48af2de86bd4cd7126be4e13": "ODOS_ROUTER_V2",
    "0xd9e1ce17f2641f24ae83637ab66a2cca9c378b9f": "SUSHISWAP_ROUTER",
    "0x881d40237659c251811cec9c364ef91dc08d300c": "METAMASK_SWAP_ROUTER",
}
ROUTERS_ARBITRUM = {
    "0xe592427a0aece92de3edee1f18e0157c05861564": "UNISWAP_V3_SWAPROUTER",
    "0x68b3465833fb72a70ecdf485e0e4c7bd8665fc45": "UNISWAP_SWAPROUTER02",
    "0x4c60051384bd2d3c01bfc845cf5f4b44bcbe9de5": "UNISWAP_UNIVERSAL_ROUTER_V1",
    "0xec8b0f7ffe3ae75d7ffab09429e3675bb63503e4": "UNISWAP_UNIVERSAL_ROUTER_OLD",
    "0x3fc91a3afd70395cd496c647d5a6cc9d4b2b7fad": "UNISWAP_UNIVERSAL_ROUTER",
    "0xa51afafe0263b40edaef0df8781ea9aa03e381a3": "UNISWAP_UNIVERSAL_ROUTER_ARB",
    "0x1111111254fb6c44bac0bed2854e76f90643097d": "1INCH_V4",
    "0x1111111254eeb25477b68fb85ed929f73a960582": "1INCH_V5",
    "0x111111125421ca6dc452d289314280a0f8842a65": "1INCH_V6",
    "0xdef1c0ded9bec7f1a1670819833240f027b25eff": "0X_EXCHANGE_PROXY",
    "0xdef171fe48cf0115b1d80b88dc8eab59176fee57": "PARASWAP_AUGUSTUS_V5",
    "0x6a000f20005980200259b80c5102003040001068": "PARASWAP_AUGUSTUS_V6",
    "0xa669e7a0d4b3e4fa48af2de86bd4cd7126be4e13": "ODOS_ROUTER_V2",
    "0x1b02da8cb0d097eb8d57a175b88c7d8b47997506": "SUSHISWAP_ROUTER",
}

# ---------------------------------------------------------------- reserved-window guard
RESERVED_START = dt.date(2024, 7, 1)
RESERVED_END = dt.date(2026, 6, 28)


def assert_not_reserved(d: dt.date):
    if RESERVED_START <= d <= RESERVED_END:
        raise RuntimeError(f"refusing to read reserved P1A window date {d}")


# ---------------------------------------------------------------- create2 pool addresses
def _pad32(h: str) -> bytes:
    return bytes.fromhex(h.replace("0x", "").rjust(64, "0"))


def v3_pool_address(tok_a: str, tok_b: str, fee: int, factory: str = V3_FACTORY) -> str:
    t0, t1 = sorted([tok_a.lower(), tok_b.lower()])
    salt = keccak256(_pad32(t0) + _pad32(t1) + fee.to_bytes(32, "big"))
    h = keccak256(b"\xff" + bytes.fromhex(factory[2:]) + salt + bytes.fromhex(V3_INIT_CODE_HASH))
    return "0x" + h[12:].hex()


def v2_pair_address(tok_a: str, tok_b: str, factory_hex: str, init_hash: str) -> str:
    t0, t1 = sorted([tok_a.lower(), tok_b.lower()])
    salt = keccak256(bytes.fromhex(t0[2:]) + bytes.fromhex(t1[2:]))
    h = keccak256(b"\xff" + bytes.fromhex(factory_hex) + salt + bytes.fromhex(init_hash))
    return "0x" + h[12:].hex()


# ---------------------------------------------------------------- polite JSON-RPC
RPC = {"eth": "https://eth.drpc.org", "arb": "https://arb1.arbitrum.io/rpc"}
_last = {"t": 0.0}


def rpc(chain: str, method: str, params, retries: int = 6):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode()
    delay = 1.0
    for k in range(retries):
        wait = 0.35 - (time.time() - _last["t"])   # <= ~3 requests/second
        if wait > 0:
            time.sleep(wait)
        _last["t"] = time.time()
        try:
            req = urllib.request.Request(RPC[chain], data=body, headers={"Content-Type": "application/json",
                                                                         "User-Agent": "research-script/0.1"})
            with urllib.request.urlopen(req, timeout=60) as r:
                out = json.loads(r.read())
            if "error" in out:
                raise RuntimeError(str(out["error"]))
            return out["result"]
        except Exception as e:  # noqa: BLE001
            if k == retries - 1:
                raise
            time.sleep(delay)
            delay *= 2


def block_ts(chain: str, bn: int) -> int:
    return int(rpc(chain, "eth_getBlockByNumber", [hex(bn), False])["timestamp"], 16)


def utc(ts: int) -> str:
    return dt.datetime.fromtimestamp(ts, dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
