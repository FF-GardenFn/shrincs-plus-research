"""First check of the tool's snapshot stage against the publisher's per-type table of the same block.

    python3 -I -B first_check.py <work dir>/snapshot/coins.db <work dir>/snapshot/meta.json quantum-by-type-2026-12-06.csv

Use --tables instead of the three paths for a reconstruction from the published totals.
Reads the class totals straight from the snapshot database (no scan needed). Exit 0 when every class of the public
table has the same number of outputs and the same satoshis.
"""
import csv, json, sqlite3, sys

from pathlib import Path
if sys.argv[1:] == ["--tables"]:
    t = Path(__file__).resolve().parents[1] / "tables"
    summary = json.loads((t / "summary.json").read_text())
    mine = {r["script_class"]: (int(r["coins"]), int(r["satoshis"]))
            for r in csv.DictReader((t / "by-type.csv").open())}
    meta = dict(base=summary["base_hash"], distinct_hashed=summary["distinct_hashed_scripts"],
                **summary["totals"])
    public = t / "public/quantum-by-type-2026-12-06.csv"
    print("Reconstruction from by-type.csv and summary.json. No database read.")
else:
    public = sys.argv[3]
    db = sqlite3.connect(f"file:{sys.argv[1]}?mode=ro", uri=True)
    meta = json.load(open(sys.argv[2]))
    HASHED = ("p2pkh", "p2wpkh", "p2sh", "p2wsh")
    mine = {}
    for tag, n, sats in db.execute("SELECT substr(k,1,1), sum(n), sum(sats) FROM coin GROUP BY 1"):
        mine[HASHED[tag[0]]] = (n, sats)
    for cls, n, sats in db.execute("SELECT cls, sum(n), sum(sats) FROM other GROUP BY 1"):
        mine[cls] = (n, sats)
print("snapshot base", meta["base"], "coins", meta["coins"], "satoshis", meta["satoshis"], "distinct hashed scripts", meta["distinct_hashed"])
want = {r["output_type"]: (int(r["outputs"]), int(r["amount_sats"])) for r in csv.DictReader(open(public))}
bad = 0
print(f"{'class':16}{'outputs (tool)':>16}{'outputs (public)':>18}{'satoshis (tool)':>22}{'satoshis (public)':>22}")
for cls in sorted(set(want) | set(mine)):
    a, b = mine.get(cls, (0, 0)), want.get(cls, (0, 0))
    flag = "" if a == b else "   DIFFERENT"
    bad += a != b
    print(f"{cls:16}{a[0]:>16,}{b[0]:>18,}{a[1]:>22,}{b[1]:>22,}{flag}")
ta = tuple(map(sum, zip(*mine.values()))); tb = tuple(map(sum, zip(*want.values())))
print(f"{'TOTAL':16}{ta[0]:>16,}{tb[0]:>18,}{ta[1]:>22,}{tb[1]:>22,}{'' if ta == tb else '   DIFFERENT'}")
assert ta == (meta["coins"], meta["satoshis"])
print("FIRST CHECK", "PASS" if not bad and ta == tb else f"{bad} classes differ")
sys.exit(1 if bad or ta != tb else 0)
