"""Independent exhaustive check: walk active nodes bottom-up, not by subtree DP."""
from collections import Counter
from itertools import combinations
from math import comb
from frontier import counts, smallest_cap, unrank
from opening import make_opening, verify_opening


def siblings_for(leaves, height):
    active = set(leaves)
    total = 0
    for _ in range(height):
        total += sum((i ^ 1) not in active for i in active)
        active = {i // 2 for i in active}
    return total


def by_occupied_levels(height, k):
    # r parents give s children: s-r parents fork, every other parent has
    # a left/right choice and contributes one sibling. No subtree convolution.
    path_counts = {(1, 0): 1}
    for _ in range(height):
        nxt = Counter()
        for (r, prior), n in path_counts.items():
            for s in range(r, min(2*r, k) + 1):
                one_child = 2*r-s
                nxt[s, prior+one_child] += n * comb(r, s-r) * 2**one_child
        path_counts = nxt
    return {siblings: n for (active, siblings), n in path_counts.items() if active == k}


def run():
    examined = 0
    for height in range(5):
        for k in range(min(4, 1 << height) + 1):
            subsets = set(combinations(range(1 << height), k))
            by_size = Counter(siblings_for(x, height) for x in subsets)
            assert counts(height, k) == by_size
            rebuilt = set()
            for size, n in by_size.items():
                for index in range(n):
                    x = unrank(height, k, size, index)
                    assert x not in rebuilt and siblings_for(x, height) == size
                    rebuilt.add(x)
            assert rebuilt == subsets
            for bits in range(len(subsets).bit_length()):
                cap, ways = smallest_cap(height, k, bits)
                assert sum(v for s, v in by_size.items() if s < cap) < 2 ** bits <= ways
            examined += len(subsets)
    print(f"Verified exact counts, one-to-one decoding, and tight caps on {examined} subsets.")
    # Small full wire domain, including canonical zero padding, root and slot binding.
    xs = [i.to_bytes(16, "big") for i in range(16)]
    for j in range(1024):
        root, wire = make_opening(xs, 4, 4, 10, j)
        verify = lambda root, wire, idx: verify_opening(root, wire, 4, 4, 10, idx)
        assert len(wire) == 176 and verify(root, wire, j)
        assert not verify(root, wire, j ^ 1)
        assert not verify(root, wire[:-1], j) and not verify(root, wire + b"x", j)
        assert not verify(bytes(16), wire, j)
        for offset in {0, len(wire)//2, len(wire)-1}:
            changed = bytearray(wire)
            changed[offset] ^= 1
            assert not verify(root, bytes(changed), j)
    # A second counting algorithm checks every stratum at the large parameters.
    assert by_occupied_levels(10, 20) == counts(10, 20)
    assert sum(by_occupied_levels(10, 20).values()) == comb(1024, 20)
    # Exercise both ends of the full-size 128-bit index range.
    ys = [i.to_bytes(16, "big") for i in range(1024)]
    for j in (0, 1, 2**127, 2**128-1):
        root, wire = make_opening(ys, 10, 20, 128, j)
        assert len(wire) == 1584 and verify_opening(root, wire, 10, 20, 128, j)
    print("Verified all 1,024 small wire openings, rejection controls, and four 128-bit index vectors.")


if __name__ == "__main__":
    run()
