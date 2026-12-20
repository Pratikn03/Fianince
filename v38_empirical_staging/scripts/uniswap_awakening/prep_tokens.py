"""Step 0b: token list files and the computed (CREATE2) Uniswap v3 candidate pool set per chain."""
import os, sys, json, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *  # noqa

s0 = json.load(open(os.path.join(DATA, "step0.json")))
chain = sys.argv[1]
if chain == "eth":
    meta = s0["mainnet_token_meta"]
    toks = {}
    for s, a in MAINNET_TOKENS.items():
        d = meta[s]["decimals"]
        if d is None and s == "sETH2":
            d = 18   # StakeWise sETH2: 18 decimals (symbol() reverted via RPC; see AMENDMENTS A2)
        toks[s] = [a, d]
else:
    toks = json.load(open(os.path.join(DATA, "tokens_arb_manual.json")))
json.dump(toks, open(os.path.join(DATA, f"tokens_{chain}.json"), "w"), indent=1)
pools = {}
addrs = sorted(v[0] for v in toks.values())
for a, b in itertools.combinations(addrs, 2):
    for fee in (100, 500, 3000, 10000):
        pools[v3_pool_address(a, b, fee)] = [min(a, b), max(a, b), fee]
json.dump(pools, open(os.path.join(DATA, f"v3_candidate_pools_{chain}.json"), "w"))
print(chain, len(toks), "tokens", len(pools), "candidate v3 pools")
