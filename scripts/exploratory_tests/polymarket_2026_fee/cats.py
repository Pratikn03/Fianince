"""Category of a market from its fee type, slug and tags. Frozen with the plan."""
CATS = ["ALT", "BTCFAST", "WEATHER", "CULTURE", "ECON", "MENTIONS", "FINANCE", "TECH", "SPORTS", "GEO"]
# change in the taker coefficient, in units of 0.01 (published tables of 12 and 28 November 2026)
CHANGE = dict(ALT=-6, BTCFAST=-2, WEATHER=-4, CULTURE=-4, ECON=-4, MENTIONS=-3, FINANCE=1, TECH=1, SPORTS=0, GEO=0)
OLD = dict(ALT=.07, BTCFAST=.07, WEATHER=.05, CULTURE=.05, ECON=.05, MENTIONS=.04, FINANCE=.04, TECH=.04, SPORTS=.05, GEO=0.0)
NEW = {c: round(OLD[c] + CHANGE[c] / 100, 4) for c in CATS}
WEIGHT = dict(ALT=2.3, BTCFAST=2.3, WEATHER=1.7, CULTURE=1.7, ECON=1.7, MENTIONS=1.3, FINANCE=1.3, TECH=1.3, SPORTS=1.0, GEO=0.0)
PREFIX = (("crypto", "ALT"), ("weather", "WEATHER"), ("culture", "CULTURE"), ("economics", "ECON"), ("mentions", "MENTIONS"),
          ("finance", "FINANCE"), ("tech", "TECH"), ("sports", "SPORTS"))
BYTAG = (("daily-temperature", "WEATHER"), ("weather", "WEATHER"), ("mention-markets", "MENTIONS"), ("up-or-down", "FINANCE"),
         ("pop-culture", "CULTURE"), ("finance", "FINANCE"), ("tech", "TECH"), ("economy", "ECON"))


def category(fee_type, slug, tags):
    """Return one of CATS, or 'X' (politics, elections, other, football and basketball leagues with fee holidays)."""
    t, s, f = set(tags or ()), slug or "", fee_type or ""
    if s.startswith(("btc-updown-5m", "btc-updown-15m")):
        return "BTCFAST"
    if t & {"elections", "midterms", "nfl", "cfb", "nba"} or s.startswith(("nfl-", "cfb-", "nba-")) or "nfl" in f:
        return "X"
    for p, c in PREFIX:
        if f.startswith(p):
            return c
    if f.startswith("zero"):
        if "sports" in t:
            return "X"
        return next((c for g, c in BYTAG if g in t), "X")
    if not f:
        return "GEO" if t & {"geopolitics", "world"} else "X"
    return "X"
