"""Read-only: the spread of hashed coins over scripts with exact satoshis (the first version printed whole BTC).

CSV on stdout: script_class,coins_held,scripts,coins,satoshis  (class ALL repeats the sum over the four classes).
Usage: coins_per_script_exact.py SNAPSHOT_DB
"""
import sqlite3
import sys

db = sqlite3.connect(f"file:{sys.argv[1]}?mode=ro&immutable=1", uri=True)
HASHED = ("p2pkh", "p2wpkh", "p2sh", "p2wsh")
edges = (1, 2, 10, 100, 1000, 10**9)
names = ("1", "2 to 9", "10 to 99", "100 to 999", "1,000 or more")
agg = {}
cur_k, n, sats = None, 0, 0


def flush():
    if cur_k is None:
        return
    b = next(i for i in range(5) if edges[i] <= n < edges[i + 1])
    for cls in (HASHED[cur_k[0]], "ALL"):
        a = agg.setdefault((cls, b), [0, 0, 0])
        a[0] += 1
        a[1] += n
        a[2] += sats


for k, cn, cs in db.execute("SELECT k, n, sats FROM coin ORDER BY k"):
    if k != cur_k:
        flush()
        cur_k, n, sats = k, 0, 0
    n += cn
    sats += cs
flush()
print("script_class,coins_held,scripts,coins,satoshis")
for cls in HASHED + ("ALL",):
    for b in range(5):
        v = agg.get((cls, b), [0, 0, 0])
        print(f'{cls},"{names[b]}",{v[0]},{v[1]},{v[2]}')
