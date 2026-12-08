"""Canonical four-counter encoding for a bounded sequence of public first-hit searches."""
from functools import cache
from math import prod

RANGES = (1021063, 1021063, 1124211, 1104943)
BUDGET = 50
HIGH_BASES = (273,) * 12 + (132,) * 168
LOW_BITS = (120,) * 12 + (97,) + (121,) * 128 + (120,) * 40
S = 2896


@cache
def capacity(ranges, budget):
    """Number of states used by this code. A probe never needs sorting by its answer."""
    if not ranges:
        return 1
    if budget < len(ranges) or min(ranges) < 1:
        raise ValueError("more probes or positive ranges needed")
    n = ranges[0]
    strides = [capacity(ranges[1:], budget - k)
               for k in range(1, budget - len(ranges) + 2)]
    lo, hi = 0, n * strides[0]
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if sum(mid // stride for stride in strides) >= n:
            hi = mid
        else:
            lo = mid
    return hi


@cache
def rows(ranges, budget):
    """(reserved probes, start, width, suffix-state count), partitioning the first coordinate."""
    n, state_count = ranges[0], capacity(ranges, budget)
    out = []
    start = 0
    for k in range(1, budget - len(ranges) + 2):
        stride = capacity(ranges[1:], budget - k)
        width = min(n - start, state_count // stride)
        out.append((k, start, width, stride))
        start += width
        if start == n:
            break
    assert start == n
    return tuple(out)


def encode(counters, ranges=RANGES, budget=BUDGET):
    if len(ranges) != len(counters):
        raise ValueError("wrong number of counters")
    if not ranges:
        return 0
    for k, start, width, stride in rows(ranges, budget):
        if start <= counters[0] < start + width:
            return ((counters[0] - start) * stride
                    + encode(counters[1:], ranges[1:], budget - k))
    raise ValueError("counter outside its signing range")


def recover(state, predicate, ranges=RANGES, budget=BUDGET):
    """predicate(prefix, counter) can depend on all prior hits. At most budget calls."""
    if not 0 <= state < capacity(ranges, budget):
        return None
    prefix = ()
    while ranges:
        for k, start, width, stride in rows(ranges, budget):
            j, rest = divmod(state, stride)
            if j < width and predicate(prefix, start + j):
                prefix += (start + j,)
                state, ranges, budget = rest, ranges[1:], budget - k
                break
        else:
            return None
    return prefix if state == 0 else None


COUNTER_STATES = capacity(RANGES, BUDGET)
SMALL_STATES = COUNTER_STATES * prod(HIGH_BASES)
SMALL_BITS = (SMALL_STATES - 1).bit_length()
assert SMALL_BITS + sum(LOW_BITS) == S * 8


def pack(counters, highs, lows):
    """Highs: twelve slots then 128 chains and 40 siblings. Lows: slots, salt, chains, siblings."""
    if len(highs) != len(HIGH_BASES) or len(lows) != len(LOW_BITS):
        raise ValueError("wrong node count")
    high = 0
    for d, radix in reversed(list(zip(highs, HIGH_BASES, strict=True))):
        if not 0 <= d < radix:
            raise ValueError("high node digit out of range")
        high = high * radix + d
    raw = 0
    for d, bits in reversed(list(zip(lows, LOW_BITS, strict=True))):
        if not 0 <= d < 1 << bits:
            raise ValueError("low node digit out of range")
        raw = (raw << bits) | d
    value = (raw << SMALL_BITS) | (high * COUNTER_STATES + encode(counters))
    return value.to_bytes(S, "little")


def unpack(blob):
    """Byte parser only; public WOTS queries resolve the returned counter state."""
    if len(blob) != S:
        return None
    raw, small = divmod(int.from_bytes(blob, "little"), 1 << SMALL_BITS)
    if small >= SMALL_STATES:
        return None
    high, state = divmod(small, COUNTER_STATES)
    highs, lows = [], []
    for radix in HIGH_BASES:
        high, d = divmod(high, radix)
        highs.append(d)
    for bits in LOW_BITS:
        raw, d = divmod(raw, 1 << bits)
        lows.append(d)
    assert high == raw == 0
    return state, tuple(highs), tuple(lows)
