#!/usr/bin/env python3
"""Checks on the full pass: internal reconciliation, the public table, the earlier censuses.

Run from this directory: python3 -I crosscheck.py > crosscheck.out
Exit 0 only if every exact check holds. The comparisons with duncan0k (block 975,019) and shridlock
(block 978,760) are printed as differences: other blocks and other counting rules, so no equality is expected.
"""
import csv
import json
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
PUBLIC = HERE / "tables" / "public"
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


T = HERE / "tables"
summary = json.loads((T / "summary.json").read_text())
bytype = {r["script_class"]: (int(r["coins"]), int(r["satoshis"])) for r in rows(T / "by-type.csv")}
hashed = rows(T / "hashed-all.csv")
exposed = rows(T / "exposed-hashed.csv")
p2pk = rows(T / "p2pk.csv")
HASHED = ("p2pkh", "p2wpkh", "p2sh", "p2wsh")

print("== 1. exact checks")
pub = {r["output_type"]: (int(r["outputs"]), int(r["amount_sats"])) for r in rows(PUBLIC / "quantum-by-type-2026-12-06.csv")}
check("type table equals the public table at block 978,959, class by class, outputs and satoshis", bytype == pub)
tot = (sum(v[0] for v in bytype.values()), sum(v[1] for v in bytype.values()))
check(f"totals {tot[0]:,} coins and {tot[1]:,} satoshis equal the snapshot's", tot == (summary["totals"]["coins"], summary["totals"]["satoshis"]))
for c in HASHED:
    h = [r for r in hashed if r["script_class"] == c]
    check(f"{c}: hashed-all sums to the type table", (sum(int(r["coins"]) for r in h), sum(int(r["satoshis"]) for r in h)) == bytype[c])
    e = [r for r in exposed if r["script_class"] == c]
    y = [r for r in h if r["exposed"] == "yes"]
    check(f"{c}: exposed-hashed sums to hashed-all's exposed rows and to the summary",
          (sum(int(r["coins"]) for r in e), sum(int(r["satoshis"]) for r in e))
          == (sum(int(r["coins"]) for r in y), sum(int(r["satoshis"]) for r in y))
          == (summary["exposed_by_class"][c]["coins"], summary["exposed_by_class"][c]["satoshis"]))
check("p2pk table sums to the type table", (sum(int(r["coins"]) for r in p2pk), sum(int(r["satoshis"]) for r in p2pk)) == bytype["p2pk"])
pk_year = Counter()
for r in p2pk:
    pk_year[int(r["year_created"])] += int(r["satoshis"])
pub_year = {int(r["year"]): int(r["p2pk_sats"]) for r in rows(PUBLIC / "quantum-by-year-2026-12-06.csv")}
print("   p2pk by year, ours (block header time) against the public table (1,000-block intervals):")
for y in sorted(pk_year):
    d = pk_year[y] - pub_year.get(y, 0)
    print(f"     {y}: ours {btc(pk_year[y])}  public {btc(pub_year.get(y, 0))}  difference {btc(d)}")
check("p2pk by year sums to the public table's p2pk total", sum(pk_year.values()) == sum(pub_year.values()))
check("every first-publication year is at or after 2009 and at or before 2026",
      all(2009 <= r["year_first_shown"] <= 2026 for r in summary["exposed_by_first_shown_year"]))
check("no exposed coin was created before its script was first paid",
      all(int(r["year_created"]) >= int(r["year_first_paid"]) for r in exposed))
check("scan covered 978,960 blocks (0 to 978,959)", summary["scan"]["blocks"] == 978960)

print("\n== 2. the result")
supply = tot[1]
E = {c: summary["exposed_by_class"][c] for c in HASHED}
eh = sum(v["satoshis"] for v in E.values())
ec = sum(v["coins"] for v in E.values())
hs = sum(bytype[c][1] for c in HASHED)
hc = sum(bytype[c][0] for c in HASHED)
print(f"hashed coins: {hc:,} holding {btc(hs)} BTC; exposed: {ec:,} coins ({100*ec/hc:.2f}%) holding {btc(eh)} BTC ({100*eh/hs:.2f}% of hashed value, {100*eh/supply:.2f}% of all unspent value)")
for c in HASHED:
    r = summary["exposed_by_class_and_route"][c]
    own, away = r["its own script was spent before"], r["the key was shown elsewhere"]
    print(f"  {c}: exposed {E[c]['coins']:,} of {bytype[c][0]:,} coins ({100*E[c]['coins']/bytype[c][0]:.2f}%), {btc(E[c]['satoshis'])} of {btc(bytype[c][1])} BTC ({100*E[c]['satoshis']/bytype[c][1]:.2f}%); own script spent {btc(own['satoshis'])} BTC in {own['coins']:,}; shown elsewhere only {btc(away['satoshis'])} BTC in {away['coins']:,}")
away = sum(summary["exposed_by_class_and_route"][c]["the key was shown elsewhere"]["satoshis"] for c in HASHED)
awayc = sum(summary["exposed_by_class_and_route"][c]["the key was shown elsewhere"]["coins"] for c in HASHED)
print(f"  shown elsewhere only, all classes: {btc(away)} BTC in {awayc:,} coins")
visible = bytype["p2pk"][1] + bytype["p2tr"][1] + bytype["multisig"][1]
print(f"visible by type (p2pk + p2tr + bare multisig): {btc(visible)} BTC")
print(f"all exposed: {btc(visible + eh)} BTC, {100*(visible+eh)/supply:.2f}% of {btc(supply)} BTC unspent")

print("\nexposed hashed value by the year the script was first paid:")
fp = Counter(); fpc = Counter()
for r in exposed:
    fp[int(r["year_first_paid"])] += int(r["satoshis"]); fpc[int(r["year_first_paid"])] += int(r["coins"])
run = 0
for y in sorted(fp):
    run += fp[y]
    print(f"  {y}: {fpc[y]:>10,} coins  {btc(fp[y]):>14} BTC  {100*fp[y]/eh:6.2f}%  cumulative {100*run/eh:6.2f}%")
for lo, hi in ((2009, 2011), (2009, 2012), (2009, 2013), (2014, 2019), (2020, 2026)):
    s = sum(v for y, v in fp.items() if lo <= y <= hi); n = sum(v for y, v in fpc.items() if lo <= y <= hi)
    print(f"  first paid {lo} to {hi}: {btc(s)} BTC ({100*s/eh:.2f}%) in {n:,} coins")

print("\nexposed hashed value by the year the coin was created, against all hashed value of that year:")
cy = Counter(); ay = Counter()
for r in hashed:
    ay[int(r["year_created"])] += int(r["satoshis"])
    if r["exposed"] == "yes":
        cy[int(r["year_created"])] += int(r["satoshis"])
for y in sorted(ay):
    print(f"  {y}: exposed {btc(cy[y]):>14} of {btc(ay[y]):>14} BTC  {100*cy[y]/ay[y]:6.2f}%")

print("\nexposed hashed value: years between the script's first payment and the coin's creation:")
gap = Counter(); gapc = Counter()
for r in exposed:
    g = int(r["year_created"]) - int(r["year_first_paid"])
    b = "same year" if g == 0 else "1 year" if g == 1 else "2 to 4 years" if g <= 4 else "5 to 9 years" if g <= 9 else "10 years or more"
    gap[b] += int(r["satoshis"]); gapc[b] += int(r["coins"])
for b in ("same year", "1 year", "2 to 4 years", "5 to 9 years", "10 years or more"):
    print(f"  {b}: {gapc[b]:,} coins, {btc(gap[b])} BTC ({100*gap[b]/eh:.2f}%)")

print("\nexposed hashed value by kind shown:")
kd = Counter(); kc = Counter()
for r in exposed:
    kd[r["script_class"], r["kind_shown"]] += int(r["satoshis"]); kc[r["script_class"], r["kind_shown"]] += int(r["coins"])
for (c, k), s in sorted(kd.items(), key=lambda kv: -kv[1])[:40]:
    print(f"  {c} | {k} | {kc[c, k]:,} coins | {btc(s)} BTC | {100*s/eh:.2f}%")
print(f"  ({len(kd)} class and kind pairs in all)")

print("\nexposed hashed value by year first shown (summary):")
sy = Counter()
for r in summary["exposed_by_first_shown_year"]:
    sy[r["year_first_shown"]] += r["satoshis"]
for y in sorted(sy):
    print(f"  {y}: {btc(sy[y])} BTC ({100*sy[y]/eh:.2f}%)")

print("\n== 3. against the earlier censuses (other blocks, other rules: differences, not checks)")
D = {"p2pkh": 1162510.91, "p2wpkh": 2137831.72, "hashed": 5227521.66, "visible": 1937232.46, "all": 7164754.12}
print("duncan0k, block 975,019 (3,940 blocks earlier):")
for k, ours in (("p2pkh", E["p2pkh"]["satoshis"]), ("p2wpkh", E["p2wpkh"]["satoshis"]), ("hashed", eh), ("visible", visible), ("all", visible + eh)):
    print(f"  {k}: his {D[k]:,.2f}  ours {btc(ours)}  difference {ours/1e8 - D[k]:+,.2f} BTC ({100*(ours/1e8 - D[k])/D[k]:+.2f}%)")
print("shridlock, block 978,760 (199 blocks earlier): 5,361,749 BTC on 8,920,673 spent-from hash addresses of 51,965,403 funded")
own = sum(summary["exposed_by_class_and_route"][c]["its own script was spent before"]["satoshis"] for c in HASHED)
print(f"  ours, own script spent before: {btc(own)} BTC; difference {own/1e8 - 5361749:+,.2f} BTC ({100*(own/1e8 - 5361749)/5361749:+.2f}%)")
print(f"  ours, distinct hashed scripts holding a coin: {summary['distinct_hashed_scripts']:,}; his funded hash addresses 51,965,403; difference {summary['distinct_hashed_scripts'] - 51965403:+,}")
print("shridlock, block 978,760, p2pk: 1,709,518.79 BTC in 44,439 outputs")
print(f"  ours: {btc(bytype['p2pk'][1])} BTC in {bytype['p2pk'][0]:,} outputs; difference {bytype['p2pk'][1]/1e8 - 1709518.79:+,.2f} BTC, {bytype['p2pk'][0] - 44439:+,} outputs")
cb = Counter()
for r in p2pk:
    if r["coinbase"] == "yes" and int(r["year_created"]) in (2009, 2010):
        cb["sats"] += int(r["satoshis"]); cb["n"] += int(r["coins"])
print(f"  ours, p2pk block rewards created 2009 and 2010 still unspent: {btc(cb['sats'])} BTC in {cb['n']:,} outputs (his reward split: 1,642,150 BTC, of which 10,550 moved by block 979,094)")
pkc = Counter()
for r in p2pk:
    pkc[r["coinbase"], "sats"] += int(r["satoshis"]); pkc[r["coinbase"], "n"] += int(r["coins"])
    pkc["kind", r["key_kind"], "sats"] += int(r["satoshis"]); pkc["kind", r["key_kind"], "n"] += int(r["coins"])
print(f"  ours, p2pk: block rewards {btc(pkc['yes','sats'])} BTC in {pkc['yes','n']:,} outputs ({100*pkc['yes','sats']/bytype['p2pk'][1]:.2f}%); other {btc(pkc['no','sats'])} BTC in {pkc['no','n']:,}")
for k in ("uncompressed", "compressed", "hybrid"):
    print(f"  ours, p2pk {k} keys: {btc(pkc['kind',k,'sats'])} BTC in {pkc['kind',k,'n']:,} outputs")
print("\nRESULT", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
