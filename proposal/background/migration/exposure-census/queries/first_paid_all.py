#!/usr/bin/env python3
"""Read-only: every hashed coin by class, exposure and the year its script was first paid.

The tool's `hashed-all.csv` gives exposed and unexposed coins by the year the coin was created;
`exposed-hashed.csv` gives the year the script was first paid for exposed coins only. This adds the missing
cell: the year of first payment for the unexposed too, with a count of scripts. Same walk as the tool's table
writer. Output is CSV on stdout: script_class,exposed,year_first_paid,scripts,coins,satoshis.

Usage: first_paid_all.py WORK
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
        key = (CLASSES[k[0]], "no" if row[2] is None else "yes", years[row[1]])
        n = s = 0
        for _, _, cn, cs in group:
            n += cn
            s += cs
        t[key + ("scripts",)] += 1
        t[key + ("coins",)] += n
        t[key + ("sats",)] += s
    assert next(observed, None) is None
    print("script_class,exposed,year_first_paid,scripts,coins,satoshis")
    for key in sorted({k[:3] for k in t}):
        print(",".join(map(str, key + (t[key + ("scripts",)], t[key + ("coins",)], t[key + ("sats",)]))))


if __name__ == "__main__":
    main(sys.argv[1])
