set -e
cd "$(dirname "$0")"
python meta.py 2026-11-21
python collect.py index
python collect.py frame 2026-11-21
python collect.py wallets 2026-11-07 2026-11-21 250
python lookup.py
python analyze.py final > final.log 2>&1
