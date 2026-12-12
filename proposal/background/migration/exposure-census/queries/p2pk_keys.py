#!/usr/bin/env python3
"""Read-only: how the pay-to-public-key coins are spread over distinct keys.

One pass over the node's snapshot with the tool's reader (btcensus.snapshot). The tables count outputs; a rule
that limits what leaves "a coin" per period must say whether the unit is the output or the key, so this counts
both. Prints the distinct keys, keys by number of outputs held, keys and outputs by balance, the count of
outputs of exactly 50 BTC, and the ten largest keys.

Usage: PYTHONPATH=<tool>/census python3 p2pk_keys.py SNAPSHOT
"""
import sys
from collections import Counter

from btcensus.snapshot import coins, read_header

BTC = 10**8


def btc(s):
    return f"{s / 1e8:,.2f}"


def main(path):
    keys = {}                 # key -> [outputs, sats, coinbase outputs, lowest height, highest height]
    outs = Counter()
    seen = total = 0
    with open(path, "rb") as f:
        meta = read_header(f)
        for c in coins(f, meta):
            seen += 1
            total += c.amount
            if c.cls != "p2pk":
                continue
            r = keys.get(c.key)
            if r is None:
                keys[c.key] = [1, c.amount, int(c.coinbase), c.height, c.height]
            else:
                r[0] += 1
                r[1] += c.amount
                r[2] += int(c.coinbase)
                r[3] = min(r[3], c.height)
                r[4] = max(r[4], c.height)
            size = ("exactly 50 BTC" if c.amount == 50 * BTC else "under 1 BTC" if c.amount < BTC
                    else "1 to under 50 BTC" if c.amount < 50 * BTC else "over 50 BTC")
            outs[size, "outputs"] += 1
            outs[size, "sats"] += c.amount
            outs["all", "outputs"] += 1
            outs["all", "sats"] += c.amount
    print(f"snapshot: {seen:,} coins, {total} sats")
    print(f"p2pk: {outs['all', 'outputs']:,} outputs, {outs['all', 'sats']} sats ({btc(outs['all', 'sats'])} BTC), "
          f"{len(keys):,} distinct keys")
    print("outputs by size")
    for size in ("under 1 BTC", "1 to under 50 BTC", "exactly 50 BTC", "over 50 BTC"):
        print(f"  {size}: {outs[size, 'outputs']:,} outputs, {btc(outs[size, 'sats'])} BTC")
    held = Counter()
    bal = Counter()
    cb = Counter()
    for n, s, c, lo, hi in keys.values():
        g = "one output" if n == 1 else "two to ten" if n <= 10 else "more than ten"
        held[g, "keys"] += 1
        held[g, "outputs"] += n
        held[g, "sats"] += s
        b = ("exactly 50 BTC" if s == 50 * BTC else "under 1 BTC" if s < BTC else "1 to under 50 BTC" if s < 50 * BTC
             else "over 50 to 1,000 BTC" if s <= 1000 * BTC else "over 1,000 BTC")
        bal[b, "keys"] += 1
        bal[b, "sats"] += s
        o = "only block rewards" if c == n else "no block reward" if c == 0 else "both"
        cb[o, "keys"] += 1
        cb[o, "sats"] += s
    print("keys by outputs held")
    for g in ("one output", "two to ten", "more than ten"):
        print(f"  {g}: {held[g, 'keys']:,} keys, {held[g, 'outputs']:,} outputs, {btc(held[g, 'sats'])} BTC")
    print("keys by balance")
    for b in ("under 1 BTC", "1 to under 50 BTC", "exactly 50 BTC", "over 50 to 1,000 BTC", "over 1,000 BTC"):
        print(f"  {b}: {bal[b, 'keys']:,} keys, {btc(bal[b, 'sats'])} BTC")
    print("keys by origin of their outputs")
    for o in ("only block rewards", "both", "no block reward"):
        print(f"  {o}: {cb[o, 'keys']:,} keys, {btc(cb[o, 'sats'])} BTC")
    print("the ten largest keys")
    for k, (n, s, c, lo, hi) in sorted(keys.items(), key=lambda kv: -kv[1][1])[:10]:
        print(f"  {btc(s)} BTC | {n:,} outputs ({c:,} block rewards) | heights {lo:,} to {hi:,} | key {k.hex()[:18]}...")


if __name__ == "__main__":
    main(sys.argv[1])
