#!/usr/bin/env python3
"""The figures taken from the four extra queries, recomputed and reconciled with the tool's tables.

Run from this directory: python3 -I extra_totals.py > extra_totals.out   (exit 0 only if every reconciliation holds)
"""
import csv
import json
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
ok = True


def rows(p):
    with open(p, newline="") as f:
        return list(csv.DictReader(f))


def check(label, cond):
    global ok
    ok &= bool(cond)
    print(("PASS  " if cond else "FAIL  ") + label)


def btc(s):
    return f"{s / 1e8:,.2f}"


summary = json.loads((HERE / "tables" / "summary.json").read_text())
HASHED = ("p2pkh", "p2wpkh", "p2sh", "p2wsh")
E = {c: summary["exposed_by_class"][c] for c in HASHED}
by = {c: summary["by_type"][c] for c in HASHED}

fp = rows(HERE / "tables" / "extra" / "extra-first-paid.csv")
for c in HASHED:
    e = [r for r in fp if r["script_class"] == c and r["exposed"] == "yes"]
    a = [r for r in fp if r["script_class"] == c]
    check(f"first-paid, {c}: exposed coins and satoshis equal the summary's",
          (sum(int(r["coins"]) for r in e), sum(int(r["satoshis"]) for r in e)) == (E[c]["coins"], E[c]["satoshis"]))
    check(f"first-paid, {c}: all coins and satoshis equal the type table's",
          (sum(int(r["coins"]) for r in a), sum(int(r["satoshis"]) for r in a)) == (by[c]["coins"], by[c]["satoshis"]))
check("first-paid: scripts sum to the snapshot's distinct hashed scripts",
      sum(int(r["scripts"]) for r in fp) == summary["distinct_hashed_scripts"])
tool = Counter()
for r in rows(HERE / "tables" / "exposed-hashed.csv"):
    tool[r["script_class"], int(r["year_first_paid"])] += int(r["satoshis"])
mine = Counter()
for r in fp:
    if r["exposed"] == "yes":
        mine[r["script_class"], int(r["year_first_paid"])] += int(r["satoshis"])
check("first-paid: exposed satoshis by class and year equal the tool's exposed-hashed table, cell by cell", tool == mine)

ba = rows(HERE / "tables" / "extra" / "extra-before-after.csv")
for c in HASHED:
    e = [r for r in ba if r["script_class"] == c]
    check(f"before-or-after, {c}: coins and satoshis equal the summary's exposed",
          (sum(int(r["coins"]) for r in e), sum(int(r["satoshis"]) for r in e)) == (E[c]["coins"], E[c]["satoshis"]))

eh = sum(v["satoshis"] for v in E.values())
ec = sum(v["coins"] for v in E.values())
uh = sum(by[c]["satoshis"] for c in HASHED) - eh
print("\nexposed coins by the order of creation and first publication:")
t = Counter()
for r in ba:
    t[r["order"], "c"] += int(r["coins"])
    t[r["order"], "s"] += int(r["satoshis"])
for o in ("before", "same block", "after"):
    print(f"  {o}: {t[o, 'c']:,} coins ({100 * t[o, 'c'] / ec:.2f}%), {btc(t[o, 's'])} BTC ({100 * t[o, 's'] / eh:.2f}%)")
for c in HASHED:
    s = sum(int(r["satoshis"]) for r in ba if r["script_class"] == c)
    a = sum(int(r["satoshis"]) for r in ba if r["script_class"] == c and r["order"] == "after")
    print(f"  {c}: after {100 * a / s:.1f}%")

print("\nhashed value by the period in which the script was first paid:")
P = [(2009, 2011), (2012, 2013), (2014, 2016), (2017, 2019), (2020, 2022), (2023, 2026)]
tot = Counter()
for lo, hi in P:
    x = Counter()
    for r in fp:
        if lo <= int(r["year_first_paid"]) <= hi:
            for f in ("scripts", "coins", "satoshis"):
                x[r["exposed"], f] += int(r[f])
                tot[r["exposed"], f] += int(r[f])
    e, u = x["yes", "satoshis"], x["no", "satoshis"]
    print(f"  {lo} to {hi}: exposed {x['yes', 'scripts']:,} scripts, {btc(e)} BTC ({100 * e / eh:.2f}% of exposed); "
          f"not exposed {x['no', 'scripts']:,} scripts, {btc(u)} BTC ({100 * u / uh:.2f}%); exposed share {100 * e / (e + u):.1f}%")
check("periods cover every row", tot["yes", "satoshis"] == eh and tot["no", "satoshis"] == uh)
for lo, hi in ((2009, 2011), (2009, 2013), (2020, 2026)):
    e = sum(int(r["satoshis"]) for r in fp if r["exposed"] == "yes" and lo <= int(r["year_first_paid"]) <= hi)
    u = sum(int(r["satoshis"]) for r in fp if r["exposed"] == "no" and lo <= int(r["year_first_paid"]) <= hi)
    print(f"  first paid {lo} to {hi}: exposed {btc(e)} BTC ({100 * e / eh:.2f}%), not exposed {btc(u)} BTC ({100 * u / uh:.2f}%)")

pk = Counter()
for r in rows(HERE / "tables" / "p2pk.csv"):
    if int(r["year_created"]) <= 2011:
        pk["old"] += int(r["satoshis"])
    pk["all"] += int(r["satoshis"])
old_hashed = sum(int(r["satoshis"]) for r in fp if r["exposed"] == "yes" and int(r["year_first_paid"]) <= 2011)
print(f"\nexposed value older than BIP 32: P2PK created 2009 to 2011 {btc(pk['old'])} BTC ({100 * pk['old'] / pk['all']:.2f}% of P2PK) "
      f"+ exposed hashed on scripts first paid 2009 to 2011 {btc(old_hashed)} = {btc(pk['old'] + old_hashed)} BTC, "
      f"{100 * pk['old'] / (pk['old'] + old_hashed):.1f}% of it P2PK")

keys = (HERE / "tables" / "extra" / "extra-p2pk-keys.txt").read_text()
check("p2pk by key: the pass over the snapshot saw the same coins, satoshis and P2PK totals",
      "snapshot: 161,904,457 coins, 2012151984183232 sats" in keys and "p2pk: 44,331 outputs, 170286879102067 sats" in keys)
conc = (HERE / "tables" / "extra" / "extra-concentration.txt").read_text()
check("concentration: its exposed and unexposed totals equal the tables'",
      f"all exposed: 8,976,102 scripts, {ec:,} coins, {eh} sats" in conc and f"{uh} sats" in conc)
cps = rows(HERE / "tables" / "extra" / "extra-coins-per-script.csv")
for c in HASHED:
    x = [r for r in cps if r["script_class"] == c]
    check(f"coins per script, {c}: coins and satoshis equal the type table's",
          (sum(int(r["coins"]) for r in x), sum(int(r["satoshis"]) for r in x)) == (by[c]["coins"], by[c]["satoshis"]))
x = [r for r in cps if r["script_class"] == "ALL"]
check("coins per script: scripts sum to the snapshot's distinct hashed scripts",
      sum(int(r["scripts"]) for r in x) == summary["distinct_hashed_scripts"])
several = sum(int(r["satoshis"]) for r in x if r["coins_held"] != "1")
print(f"  scripts holding several coins: {several:,} satoshis, {btc(several)} BTC")
print("\nRESULT", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
