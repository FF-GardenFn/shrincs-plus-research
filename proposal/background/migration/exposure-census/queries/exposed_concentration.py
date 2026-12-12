#!/usr/bin/env python3
"""Read-only: how the exposed hashed value is spread over scripts.

Walks the snapshot database (one row per script and creation height) and the join's observations (one row
per script) in key order, the way the tool's table writer does, and sums each script's balance. Prints

  1. scripts, coins and satoshis by class and exposure (the satoshis must equal summary.json's);
  2. scripts and satoshis by balance band and exposure;
  3. how many scripts, largest first, hold 50%, 90%, 99% of the exposed and of the unexposed value, and what
     the largest 10, 100, 1,000, 10,000, 100,000 hold;
  4. exposed scripts by number of coins held (one, two to ten, more);
  5. the twenty largest exposed scripts: class, balance, coins, year first paid, year first shown, route, and
     the script hash, so that a published label can be looked up by hand.

Usage: exposed_concentration.py WORK   (WORK holds snapshot/coins.db and scan/result.db)
"""
import sqlite3
import sys
from array import array
from collections import Counter
from itertools import groupby
from operator import itemgetter

CLASSES = ("p2pkh", "p2wpkh", "p2sh", "p2wsh")  # the tool's tag order (btcensus/state.py, HASHED)
BANDS = [(0, "under 0.001"), (10**5, "0.001 to 0.01"), (10**6, "0.01 to 0.1"), (10**7, "0.1 to 1"),
         (10**8, "1 to 10"), (10**9, "10 to 100"), (10**10, "100 to 1,000"), (10**11, "1,000 to 10,000"),
         (10**12, "10,000 and more")]


def band(sats):
    name = BANDS[0][1]
    for floor, label in BANDS:
        if sats >= floor:
            name = label
    return name


def btc(s):
    return f"{s / 1e8:,.2f}"


def main(work):
    db = sqlite3.connect(f"file:{work}/scan/result.db?mode=ro", uri=True)
    db.execute(f"ATTACH DATABASE 'file:{work}/snapshot/coins.db?mode=ro' AS snap")
    years = array("H")
    for h, y in db.execute("SELECT h,year FROM times ORDER BY h"):
        assert h == len(years)
        years.append(y)
    by = Counter()            # (class, exposed) -> scripts, coins, sats
    bands = Counter()         # (exposed, band) -> scripts, sats
    held = Counter()          # exposed scripts by coins held
    routes = Counter()        # exposed scripts by route flags
    balances = {True: array("Q"), False: array("Q")}
    top = []                  # (sats, ...) of exposed scripts, kept to the largest 20
    coins = db.execute("SELECT k,h,n,sats FROM snap.coin ORDER BY k,h")
    observed = db.execute("SELECT k,h,first,flags FROM observed ORDER BY k")
    for k, group in groupby(coins, itemgetter(0)):
        row = next(observed)
        assert row[0] == k, "observations disagree with snapshot keys"
        _, paid, first, flags = row
        n = s = 0
        for _, _, cn, cs in group:
            n += cn
            s += cs
        exposed = first is not None
        cls = CLASSES[k[0]]
        by[cls, exposed, "scripts"] += 1
        by[cls, exposed, "coins"] += n
        by[cls, exposed, "sats"] += s
        b = band(s)
        bands[exposed, b, "scripts"] += 1
        bands[exposed, b, "sats"] += s
        balances[exposed].append(s)
        if exposed:
            held["one" if n == 1 else "two to ten" if n <= 10 else "more than ten", "scripts"] += 1
            held["one" if n == 1 else "two to ten" if n <= 10 else "more than ten", "sats"] += s
            routes[flags, "scripts"] += 1
            routes[flags, "sats"] += s
            if len(top) < 20 or s > top[-1][0]:
                top.append((s, cls, n, years[paid], years[first >> 10], flags, k.hex()))
                top.sort(reverse=True)
                del top[20:]
    assert next(observed, None) is None

    print("1. by class and exposure")
    names = sorted({c for c, _, _ in by})
    for cls in names:
        for exposed in (True, False):
            print(f"  {cls} {'exposed' if exposed else 'not exposed'}: "
                  f"{by[cls, exposed, 'scripts']:,} scripts, {by[cls, exposed, 'coins']:,} coins, "
                  f"{by[cls, exposed, 'sats']} sats ({btc(by[cls, exposed, 'sats'])} BTC)")
    for exposed in (True, False):
        t = {f: sum(by[c, exposed, f] for c in names) for f in ("scripts", "coins", "sats")}
        print(f"  all {'exposed' if exposed else 'not exposed'}: {t['scripts']:,} scripts, {t['coins']:,} coins, "
              f"{t['sats']} sats ({btc(t['sats'])} BTC)")

    print("2. by balance of the script")
    for exposed in (True, False):
        total = sum(balances[exposed])
        for _, label in BANDS:
            sc, sa = bands[exposed, label, "scripts"], bands[exposed, label, "sats"]
            print(f"  {'exposed' if exposed else 'not exposed'} | {label} BTC | {sc:,} scripts | {btc(sa)} BTC | "
                  f"{100 * sa / total:.2f}% of the value")

    print("3. concentration, largest scripts first")
    for exposed in (True, False):
        v = sorted(balances[exposed], reverse=True)
        total = sum(v)
        run = 0
        marks = {0.5: None, 0.9: None, 0.99: None}
        tops = {}
        for i, s in enumerate(v, 1):
            run += s
            for m in marks:
                if marks[m] is None and run >= m * total:
                    marks[m] = i
            if i in (10, 100, 1000, 10000, 100000, 1000000):
                tops[i] = run
        label = "exposed" if exposed else "not exposed"
        print(f"  {label}: {len(v):,} scripts, {btc(total)} BTC")
        for m, i in marks.items():
            print(f"    {int(m * 100)}% of the value is on the largest {i:,} scripts")
        for i, r in tops.items():
            print(f"    the largest {i:,} hold {btc(r)} BTC, {100 * r / total:.2f}%")

    print("4. exposed scripts by coins held")
    for label in ("one", "two to ten", "more than ten"):
        print(f"  {label}: {held[label, 'scripts']:,} scripts, {btc(held[label, 'sats'])} BTC")
    print("   exposed scripts by route flags (1 own script spent, 2 key shown elsewhere, 3 both)")
    for f in (1, 2, 3):
        print(f"  flags {f}: {routes[f, 'scripts']:,} scripts, {btc(routes[f, 'sats'])} BTC")

    print("5. the twenty largest exposed scripts")
    for s, cls, n, paid, shown, flags, k in top:
        print(f"  {cls} | {btc(s)} BTC | {n:,} coins | first paid {paid} | first shown {shown} | flags {flags} | {k}")


if __name__ == "__main__":
    main(sys.argv[1])
