"""Real stateful hashes on public deterministic fixtures. No stateless keygen needed.

Keygen/sign/verify use the draft SHA frames. Count compressions only during
verification, after caching the public seed block as in the Performance table.
"""
from hashlib import sha256
import hmac
from baseline import N, L, W, SUM, HEIGHT, blocks, verify as expected_blocks
from wire import width, pack, expand
from ranks import C, gated

SK, SKPRF, SEED, SLROOT = (bytes(range(i, i+N)) for i in (0, 16, 32, 48))
MID = sha256(SEED + bytes(48))
charge = 0


def ad(h, i, tag, a=0, b=0, c=0):
    return (bytes([h]) + i.to_bytes(8, "big") + bytes([tag]) +
            b"".join(v.to_bytes(4, "big") for v in (a, b, c)))


def th(frame):
    global charge
    charge += blocks(len(frame))
    x = MID.copy()
    x.update(frame)
    return x.digest()[:N]


def sha(data):
    global charge
    charge += blocks(len(data))
    return sha256(data).digest()


def starts(h, i, bal, depth):
    return [th(ad(h, i, 21, (bal << 24) + (depth << 16), j) + SK) for j in range(L)]


def chain(h, i, j, x, lo, hi):
    for s in range(lo, hi):
        x = th(ad(h, i, 16, b=j, c=s) + x)
    return x


def tips(h, i, xs):
    return th(ad(h, i, 17) + b"".join(xs))


def join(h, i, x, y):
    return th(ad(h, i, 18) + x + y)


def tree(bal, depth):
    nodes, leaves = {}, set()

    def build(h, i):
        if HEIGHT-h == depth or (not bal and i == 1):
            leaves.add((h, i))
            val = tips(h, i, [chain(h, i, j, x, 0, W-1)
                              for j, x in enumerate(starts(h, i, bal, depth))])
        else:
            val = join(h, i, build(h-1, i*2), build(h-1, i*2+1))
        nodes[h, i] = val
        return val

    build(HEIGHT, 0)
    return nodes, leaves


def pos(h, i):
    return bytes([h]) + i.to_bytes(8, "big")


def digest(r, root, h, i, bound):
    return sha(r + SEED + sha(r + SEED + root + pos(h, i) + bound) + pos(h, i))


def word(h, i, md, c):
    return th(ad(h, i, 22)[:10] + md + bytes(8) + c.to_bytes(2, "big"))


def digits(x):
    return [z for b in x for z in (b >> 4, b & 15)]


def sign(nodes, h, i, bound):
    r = hmac.digest(SKPRF + bytes([255])*48, SEED + pos(h, i) + bound, "sha256")[:N]
    md = digest(r, nodes[HEIGHT, 0], h, i, bound)
    path = [nodes[h+k, (i >> k)^1] for k in range(HEIGHT-h)]
    for c in range(65536):
        ds = digits(word(h, i, md, c))
        if sum(ds) == SUM:
            break
    else:
        raise AssertionError("fixture exhausted")
    mids = [chain(h, i, j, x, 0, ds[j])
            for j, x in enumerate(starts(h, i, False, HEIGHT))]
    return (bytes([h]) + r + i.to_bytes(width(HEIGHT-h), "big") + c.to_bytes(2,"big")
            + b"".join(mids + path))


def check(old, root, bound):
    h, r = old[0], old[1:1+N]
    off = 1 + N + width(HEIGHT-h)
    i = int.from_bytes(old[1+N:off], "big")
    c = int.from_bytes(old[off:off+2], "big")
    ds = digits(word(h, i, digest(r, root, h, i, bound), c))
    if sum(ds) != SUM:
        return False
    off += 2
    node = tips(h, i, [chain(h, i, j, old[off+j*N:off+(j+1)*N], ds[j], W-1)
                       for j in range(L)])
    off += L*N
    while h < HEIGHT:
        sib = old[off:off+N]
        a, b = (sib, node) if i & 1 else (node, sib)
        h, i = h+1, i >> 1
        node = join(h, i, a, b)
        off += N
    return off == len(old) and node == root


def pad_check():
    nodes, leaves = tree(True, 2)
    assert len(leaves) == 4
    h = HEIGHT-2
    left, right = nodes[h+1, 0], nodes[h+1, 1]
    base = int.from_bytes(nodes[h, 3], "big")
    for t in range(32768):
        pad = (base ^ t).to_bytes(N, "big")
        if t:
            right = join(h+1, 1, nodes[h, 2], pad)
        if left[-1] == right[-1]:
            break
    else:
        raise AssertionError("fixture exhausted")
    nodes[h, 3] = pad
    root = join(HEIGHT, 0, left, right)
    for i in range(3):
        j = i & ~1
        own = join(h+1, i//2, nodes[h, j], nodes[h, j+1])
        opposite = left if i & 2 else right
        recovered = opposite[:-1] + own[-1:]
        pair = (recovered, own) if i & 2 else (own, recovered)
        assert recovered == opposite and join(HEIGHT, 0, *pair) == root
    print(f"B2 fixture: 3 live, 1 retired, {t} extra joins, all 3 shortened openings OK")


if __name__ == "__main__":
    nodes, leaves = tree(False, HEIGHT)
    assert leaves == {(HEIGHT-d, 1) for d in range(1, HEIGHT+1)} | {(0,0)}
    root = nodes[HEIGHT, 0]
    bound = bytes(2) + SLROOT + bytes(range(32))
    for d, i in [(1, 1), (HEIGHT, 1), (HEIGHT, 0)]:
        h = HEIGHT-d
        old = sign(nodes, h, i, bound)
        new = pack(old)
        charge = 0
        assert check(expand(new), root, bound)
        assert charge == expected_blocks(d)
        print(f"U255 d={d} i={i}: {len(old)}->{len(new)} bytes, {charge} verify compressions")
        # The six-bit rank gate carries only a residue of an already fixed sibling.
        r = old[1:1+N]
        sib = nodes[h, i^1]
        want = sib[-1] & 63
        md = digest(r, root, h, i, bound)
        for c in range(65536):
            x = int.from_bytes(word(h, i, md, c), "big")
            if x < 64*C and (x & 63) == want:
                label, ds = gated(x, 6)
                q = int.from_bytes(sib, "big") >> 6
                assert ((q << 6) + label).to_bytes(N, "big") == sib and sum(ds) == SUM
                break
        else:
            raise AssertionError("fixture exhausted")
    pad_check()
