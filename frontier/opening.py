"""Synthetic Merkle opening/verification, not a signature or official RV64IM."""

from hashlib import sha256
from hmac import compare_digest

from frontier import counts, smallest_cap, unrank


def select(h, k, bits, index):
    if not (1 <= k <= 1 << h and bits >= 0 and 0 <= index < 1 << bits):
        raise ValueError("invalid selection")
    cap, _ = smallest_cap(h, k, bits)
    for size, count in sorted(counts(h, k).items()):
        if index < count:
            return unrank(h, k, size, index), cap
        index -= count
    raise AssertionError("invalid counts")


def digest(level, pos, payload):
    # Distinguish leaf and node functions and their positions in this toy tree.
    return sha256(b"merkle-opening-by-rank v0\x00" + level.to_bytes(2, "big")
                  + pos.to_bytes(8, "big") + payload).digest()[:16]


def tree(secrets, h):
    if len(secrets) != 1 << h or any(len(s) != 16 for s in secrets):
        raise ValueError("wrong shape")
    levels = [[digest(0, i, s) for i, s in enumerate(secrets)]]
    for level in range(1, h + 1):
        row = levels[-1]
        levels.append([digest(level, i // 2, row[i] + row[i + 1])
                       for i in range(0, len(row), 2)])
    return levels


def make_opening(secrets, h, k, bits, index):
    active, cap = select(h, k, bits, index)
    levels = tree(secrets, h)
    parts = [secrets[i] for i in active]
    active = set(active)
    for level in range(h):
        for p in sorted({i // 2 for i in active}):
            for i in (2*p, 2*p+1):
                if i not in active:
                    parts.append(levels[level][i])
        active = {i // 2 for i in active}
    parts += [bytes(16)] * (k + cap - len(parts))
    return levels[h][0], b"".join(parts)


def verify_opening(root, wire, h, k, bits, index):
    leaves, cap = select(h, k, bits, index)
    if len(root) != 16 or len(wire) != 16 * (k + cap):
        return False
    active = {node: digest(0, node, wire[16*j:16*j+16])
              for j, node in enumerate(leaves)}
    cursor = 16*k
    for level in range(h):
        next_level = {}
        for p in sorted({i // 2 for i in active}):
            children = []
            for i in (2*p, 2*p+1):
                if i in active:
                    children.append(active[i])
                else:
                    children.append(wire[cursor:cursor+16])
                    cursor += 16
            next_level[p] = digest(level+1, p, b"".join(children))
        active = next_level
    return compare_digest(root, active[0]) and not any(wire[cursor:])


if __name__ == "__main__":
    import json
    # Public deterministic test material; never use these values as signing keys.
    xs = [i.to_bytes(16, "big") for i in range(16)]
    root, wire = make_opening(xs, 4, 4, 10, 617)
    print(json.dumps(dict(height=4, leaves_opened=4, index_bits=10, index=617,
                          root=root.hex(), opening=wire.hex()), indent=2))
