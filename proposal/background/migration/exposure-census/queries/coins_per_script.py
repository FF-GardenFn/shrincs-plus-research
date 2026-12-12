"""While the chain pass runs: how the hashed coins of the snapshot are spread over scripts (read-only query)."""
import sqlite3, sys
db = sqlite3.connect(f"file:{sys.argv[1]}?mode=ro&immutable=1", uri=True)
HASHED = ("p2pkh", "p2wpkh", "p2sh", "p2wsh")
edges = (1, 2, 10, 100, 1000, 10**9)
names = ("1 coin", "2 to 9", "10 to 99", "100 to 999", "1,000 or more")
agg = {}
cur_k, n, sats = None, 0, 0
def flush():
    if cur_k is None: return
    b = next(i for i in range(5) if edges[i] <= n < edges[i + 1])
    a = agg.setdefault((HASHED[cur_k[0]], b), [0, 0, 0]); a[0] += 1; a[1] += n; a[2] += sats
for k, cn, cs in db.execute("SELECT k, n, sats FROM coin ORDER BY k"):
    if k != cur_k:
        flush(); cur_k, n, sats = k, 0, 0
    n += cn; sats += cs
flush()
tot = [sum(v[i] for v in agg.values()) for i in range(3)]
print(f"{'class':8}{'coins held by the script':>26}{'scripts':>14}{'coins':>14}{'BTC':>16}{'% coins':>9}{'% BTC':>8}")
for cls in HASHED + ("ALL",):
    for b in range(5):
        rows = [v for (c, bb), v in agg.items() if bb == b and (cls == "ALL" or c == cls)]
        s = [sum(r[i] for r in rows) for i in range(3)]
        base = tot if cls == "ALL" else [sum(v[i] for (c, _), v in agg.items() if c == cls) for i in range(3)]
        print(f"{cls:8}{names[b]:>26}{s[0]:>14,}{s[1]:>14,}{s[2] / 1e8:>16,.0f}{100 * s[1] / base[1]:>8.1f}%{100 * s[2] / base[2]:>7.1f}%")
print("totals: scripts", f"{tot[0]:,}", "coins", f"{tot[1]:,}", "BTC", f"{tot[2] / 1e8:,.0f}")
