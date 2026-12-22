"""Read the up-to-congestion (UTC) path tables and the monthly volume tables from the text of the market monitor's
quarterly reports (Monitoring Analytics, section 3, converted with pdftotext -layout)."""
import re
DOCS = "/Users/pratik_n/Downloads/Machine_Markets_Local_Backups/power_events/docs/"
TYPES = ["RESIDUAL METERED EDC", "INTERFACE", "AGGREGATE", "EHVAGG", "HUB", "ZONE"]
CATS = ["import", "export", "wheel", "internal"]
MONEY = r"\(?\$[\d,]+\)?"
ROW = re.compile(r"^\s*(\S.*?)\s+([\d,]{5,})\s+(" + MONEY + r")\s+(" + MONEY + r")\s+(" + MONEY + r")\s*$")
MON = "Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec".split()

def num(s):
    v = float(re.sub(r"[^\d.]", "", s))
    return -v if s.startswith("(") else v

def split_names(left):
    t = " ".join(left.split())
    kt = next(k for k in TYPES if t.endswith(" " + k))
    t = t[: -len(kt) - 1]
    best = None
    for k in TYPES:
        for m in re.finditer(r"(?<= )" + k + r"(?= )", t):
            if best is None or m.end() > best[1]:
                best = (m.start(), m.end())
    return t[: best[0]].strip(), t[best[1]:].strip()

def paths(report):
    """{category: [first-year table, second-year table]}; table = dict(rows={(source, sink): (MW, profit)}, total=MW)."""
    txt = open(DOCS + report + ".txt", errors="replace").read().splitlines()
    out = {}
    for c in CATS:
        i = next(n for n, l in enumerate(txt) if re.search(r"Table 3-\d+ Cleared up to congestion " + c + r" bids by top 10", l))
        tabs, cur = [], {"rows": {}, "total": None}
        for l in txt[i + 1: i + 80]:
            m = ROW.match(l)
            if not m:
                continue
            name = m.group(1)
            if name.startswith("Top ten"):
                cur["top"] = num(m.group(2))
            elif name.startswith("PJM total"):
                cur["total"] = num(m.group(2)); cur["profit"] = num(m.group(5))
                tabs.append(cur); cur = {"rows": {}, "total": None}
                if len(tabs) == 2:
                    break
            else:
                cur["rows"][split_names(name)] = (num(m.group(2)), num(m.group(5)))
        assert len(tabs) == 2 and all(len(t["rows"]) == 10 for t in tabs), (report, c, [len(t["rows"]) for t in tabs])
        for t in tabs:
            assert abs(sum(v[0] for v in t["rows"].values()) - t["top"]) < 20, (report, c, "sum")
        out[c] = tabs
    return out
