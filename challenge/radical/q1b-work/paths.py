"""Synthetic half-root search; Python 3, no Lean or competition programs involved.

Hash inputs are domain separated synthetic 64-byte frames. Live credentials have
their original *logical* names. The fixed permutation below explicitly changes
some Merkle positions; no such permutation is present in the accepted entry.
Run: python3 work/paths.py [trees-per-layer] [--original]
--original tests the one-sided 11/11/10-bit neighbour at the accepted positions.
"""
from fractions import Fraction
from hashlib import sha256
from struct import pack
import sys

T = 83531
RADIX = 167 << 120


def reduce_node(d):
    return int.from_bytes(d[:15], "little") + (int.from_bytes(d[16:24], "little") % 167 << 120)


def experiment(layer, live, height, trial, original=False):
    bits = (10 if layer == 3 else 11) if original else 16
    B = 1 << bits
    inv = pow(T, -1, B)
    n = 1 << height
    half = n // 2
    hole = half - live // 2
    assert live > half and hole > 0  # old left half is full
    seed = pack("<II", layer, trial)
    headers = [b"PAIR" + seed + pack("<I", j) + bytes(16) for j in range(n)]

    def raw(j, a, b):
        return sha256(headers[j] + a.to_bytes(16, "little") + b.to_bytes(16, "little")).digest()

    def join(j, a, b):
        return reduce_node(raw(j, a, b))

    def leaf(label, j):
        return reduce_node(sha256(label + seed + pack("<I", j)).digest())

    def position(i):
        return live + i - live // 2 if not original and live // 2 <= i < half else i

    heap = [0] * (2 * n)
    credentials = [leaf(b"LIVE", i) for i in range(live)]
    positions = set(map(position, range(live)))
    left_count = half if original else live // 2
    assert len(positions) == live and sum(j < half for j in positions) == left_count
    assert sum(position(i) != i for i in range(live)) == (0 if original else hole)
    for i, a in enumerate(credentials):
        heap[n + position(i)] = a
    for j in set(range(n)) - positions:
        heap[n + j] = leaf(b"PAD", j)
    for j in reversed(range(1, n)):
        heap[j] = join(j, heap[2*j], heap[2*j + 1])

    adjustable = 2 * hole if original else hole
    size = 1 << (adjustable.bit_length() - 1)
    costs = []

    def variant(side, ctr):
        start = half * (side + 1) - size
        assert not any(j in positions for j in range(start, start + size))
        j = (n + start) // size
        # A NEW opaque-padding rule, with free ordinary arithmetic. Its
        # candidate zero is the unmodified pad-subtree root, already built.
        x = heap[j] ^ ctr
        assert 0 <= ctr < (1 << 120) and x < RADIX
        path = [(j, x)]
        while j > 3:
            other = heap[j ^ 1]
            j, right = divmod(j, 2)
            x = join(j, other, x) if right else join(j, x, other)
            path.append((j, x))
        costs.append(len(path) - 1)
        return x % B, path

    keep = 1 if original else 256
    left = {heap[2] % B: []} if original else {}
    tries = 0
    while len(left) < keep:
        if tries == 512:
            return None
        residue, path = variant(0, tries)
        left.setdefault(residue, path)
        tries += 1
    tries = 0
    while tries < max(32768, 128*B//keep):
        residue, path = variant(1, tries)
        tries += 1
        if residue in left:
            for j, x in left[residue] + path:
                heap[j] = x
            break
    else:
        return None
    assert len(set(costs)) == 1
    ordered = tuple(heap[2:4])
    pk = raw(1, *ordered)[:16]
    sides = [0, 0]
    for i, x in enumerate(credentials):
        j = n + position(i)
        while j > 3:
            other = heap[j ^ 1]
            j, right = divmod(j, 2)
            x = join(j, other, x) if right else join(j, x, other)
        side = j - 2
        sides[side] += 1
        sibling = heap[j ^ 1]
        if layer == 3:
            q, carry = divmod(sibling, T)
            sent = q >> bits
            qlo = (inv * (x - carry)) % B
            y = ((sent << bits) + qlo) * T + carry
        else:
            sent = sibling >> bits
            y = (sent << bits) + x % B
        pair = (y, x) if side else (x, y)
        assert y == sibling and y < RADIX and pair == ordered
        assert raw(1, *pair)[:16] == pk
    assert sides == [left_count, live - left_count]
    return len(costs), sum(costs), sum(costs) - (1 if original else 2) * costs[0], sum(sides)


if __name__ == "__main__":
    original = "--original" in sys.argv
    sizes = [x for x in sys.argv[1:] if x != "--original"]
    runs = int(sizes[0]) if sizes else 128
    print("layer trees paths mean_candidates mean_joins net_joins_reusing_candidate_zero")
    for layer, live, height in [(0, 992, 10), (1, 992, 10), (3, 416, 9)]:
        samples = [experiment(layer, live, height, i, original) for i in range(runs)]
        if None in samples:
            raise SystemExit(f"layer {layer}: {samples.count(None)} explicit capped failures")
        candidates, joins, net, paths = map(sum, zip(*samples))
        print(layer, runs, paths, *(str(Fraction(s, runs)) for s in (candidates, joins, net)))
