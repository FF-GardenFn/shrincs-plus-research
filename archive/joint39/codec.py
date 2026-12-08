"""Canonical recoding of the #144 A39 signature. No cryptographic key is needed."""
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
REV = "33e3093a7a0d1170ab0ef13d2229dd42e39ca647"
SLOTS = 3280
OLD_BYTES, NEW_BYTES = 3312, 3311
LO = (1 << 19) - 1
# Sorted in (top, layer 2, layer 1, layer 0) order. Only the codec uses this
# small table: the independent RV program ranks combinations by counting blocks.
ALLOWED = tuple((a,b,c,d) for d,c,b,a in product(range(16), repeat=4)
                if 5*(a+b+c) + 3*d <= 45)
INDEX = {v: i for i, v in enumerate(ALLOWED)}
assert len(INDEX) == 979

def bits(word, start, width):
    return (word >> start) & ((1 << width)-1)

def compact(old):
    if len(old) != OLD_BYTES:
        raise ValueError("parent length")
    t = int.from_bytes(old[SLOTS:], "little")
    if t >> 254:
        return None
    counters = [bits(t, 25+23*i, 23) for i in range(4)]
    rank = INDEX.get(tuple(x >> 19 for x in counters))
    if rank is None:
        return None
    out = bits(t, 0, 25)
    for i, x in enumerate(counters):
        out |= (x & LO) << (25+19*i)
    out |= rank << 101
    out |= (t >> 117) << 111
    return old[:SLOTS] + out.to_bytes(31, "little")

def expand(new):
    if len(new) != NEW_BYTES:
        raise ValueError("candidate length")
    t = int.from_bytes(new[SLOTS:], "little")
    rank = bits(t, 101, 10)
    if rank >= len(ALLOWED):
        return None
    old = bits(t, 0, 25)
    for i, hi in enumerate(ALLOWED[rank]):
        x = bits(t, 25+19*i, 19) | (hi << 19)
        old |= x << (25+23*i)
    old |= (t >> 111) << 117
    return new[:SLOTS] + old.to_bytes(32, "little")
