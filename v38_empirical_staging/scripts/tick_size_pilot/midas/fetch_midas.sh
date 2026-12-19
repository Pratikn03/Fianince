#!/bin/bash
# Download the SEC MIDAS "Metrics by Individual Security" files used by the post hoc pilot check.
# SEC asks automated clients to identify themselves: set SEC_UA to "Name email" before running, e.g.
#   SEC_UA="Your Name you@example.com" bash scripts/tick_size_pilot/midas/fetch_midas.sh
set -euo pipefail
: "${SEC_UA:?Set SEC_UA to your name and contact email}"
HERE="$(cd "$(dirname "$0")" && pwd)"
OUT="$HERE/../../../data/midas"
mkdir -p "$OUT"
BASE=https://www.sec.gov/files/opa/data/market-structure/metrics-individual-security
for q in 2016_q2 2016_q3 2016_q4 2017_q1 2017_q2 2018_q4 2019_q1; do
  code=$(curl -s -L -A "$SEC_UA" -o "$OUT/individual_security_$q.zip" -w "%{http_code}" "$BASE/individual_security_$q.zip")
  echo "$q HTTP $code $(stat -f %z "$OUT/individual_security_$q.zip" 2>/dev/null || stat -c %s "$OUT/individual_security_$q.zip") bytes"
  sleep 3
done
