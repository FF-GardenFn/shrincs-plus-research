#!/usr/bin/env python3
"""Read-only: was an exposed coin paid to its script before or after the key or script was first shown?

A coin created before the first publication was left behind when a sibling was spent (or the key appeared
elsewhere). A coin created after it was paid to a script whose key was already public. The block height
decides; the same block is its own row. Same walk as the tool's table writer. CSV on stdout:
script_class,order,year_created,coins,satoshis   (order: before, same block, after).

Usage: before_or_after.py WORK
"""
import sqlite3
import sys
from array import array
from collections import Counter
from itertools import groupby
from operator import itemgetter

CLASSES = ("p2pkh", "p2wpkh", "p2sh", "p2wsh")  # the tool's tag order (btcensus/state.py, HASHED)


def main(work):
    db = sqlite3.connect(f"file:{work}/scan/result.db?mode=ro", uri=True)
    db.execute(f"ATTACH DATABASE 'file:{work}/snapshot/coins.db?mode=ro' AS snap")
    years = array("H")
    for h, y in db.execute("SELECT h,year FROM times ORDER BY h"):
        assert h == len(years)
        years.append(y)
    t = Counter()
    coins = db.execute("SELECT k,h,n,sats FROM snap.coin ORDER BY k,h")
    observed = db.execute("SELECT k,h,first,flags FROM observed ORDER BY k")
    for k, group in groupby(coins, itemgetter(0)):
        row = next(observed)
        assert row[0] == k
        if row[2] is None:
            for _ in group:
                pass
            continue
        shown = row[2] >> 10
        cls = CLASSES[k[0]]
        for _, birth, n, s in group:
            order = "before" if birth < shown else "same block" if birth == shown else "after"
            t[cls, order, years[birth], "coins"] += n
            t[cls, order, years[birth], "sats"] += s
    assert next(observed, None) is None
    print("script_class,order,year_created,coins,satoshis")
    for key in sorted({k[:3] for k in t}):
        print(",".join(map(str, key + (t[key + ("coins",)], t[key + ("sats",)]))))


if __name__ == "__main__":
    main(sys.argv[1])
