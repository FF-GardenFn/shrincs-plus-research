"""Exact integer model of a size-bounded Merkle-opening family; not a signature."""
from functools import cache
from math import comb


@cache
def counts(height, k):
    """Histogram {number of sibling hashes sent: number of k-leaf subsets}."""
    if height < 0 or k < 0 or k > 1 << height:
        return {}
    if k == 0 or height == 0:
        return {0: 1}
    half = 1 << (height - 1)
    hist = {}
    for left in range(max(0, k - half), min(half, k) + 1):
        right = k - left
        extra = int(left == 0 or right == 0)
        for a, ways_a in counts(height - 1, left).items():
            for b, ways_b in counts(height - 1, right).items():
                n = a + b + extra
                hist[n] = hist.get(n, 0) + ways_a * ways_b
    return hist


def unrank(height, k, siblings, rank):
    """Bijection for an exact frontier size, fixed order; returns leaf indices."""
    if not 0 <= rank < counts(height, k).get(siblings, 0):
        raise ValueError("rank outside this stratum")
    if k == 0:
        return ()
    if height == 0:
        return (0,)
    half = 1 << (height - 1)
    for left in range(max(0, k - half), min(half, k) + 1):
        right = k - left
        for a, ways_a in sorted(counts(height - 1, left).items()):
            b = siblings - a - int(left == 0 or right == 0)
            ways_b = counts(height - 1, right).get(b, 0)
            block = ways_a * ways_b
            if rank < block:
                i, j = divmod(rank, ways_b)
                x = unrank(height - 1, left, a, i)
                y = unrank(height - 1, right, b, j)
                return x + tuple(half + t for t in y)
            rank -= block
    raise AssertionError("inconsistent histogram")


def smallest_cap(height, k, bits):
    """Minimum worst-case sibling count for any injective 2**bits codebook."""
    ways = 0
    for cap, count in sorted(counts(height, k).items()):
        ways += count
        if ways >= 1 << bits:
            return cap, ways
    raise ValueError("requested codebook cannot fit")


if __name__ == "__main__":
    for h, k in [(4, 4), (6, 8), (8, 12), (10, 20)]:
        hist = counts(h, k)
        assert sum(hist.values()) == comb(1 << h, k)
        full_bits = sum(hist.values()).bit_length() - 1
        for b in [full_bits, full_bits - 1, 128 if h == 10 else full_bits - 4]:
            cap, ways = smallest_cap(h, k, b)
            print(h, k, b, cap, max(hist), ways, 16 * (k + cap), sep=" | ")
