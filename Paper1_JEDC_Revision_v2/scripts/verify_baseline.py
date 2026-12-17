#!/usr/bin/env python3
"""Read-only baseline integrity check. Does not verify mathematical results."""
from pathlib import Path
import hashlib, sys
p=Path(__file__).resolve().parents[1]/'baseline'/'Paper1_SSRN_4.pdf'
expected='159dad7de69fbb4a589b29e1eb4bc51c8d8f1bdf1fbbec80e54abfe90bcb8781'
actual=hashlib.sha256(p.read_bytes()).hexdigest()
print(f'{p.name}: {actual}')
print('PASS: baseline byte integrity' if actual==expected else 'FAIL: baseline hash mismatch')
sys.exit(0 if actual==expected else 1)
