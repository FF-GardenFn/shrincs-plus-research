"""Research specification; H is SHA-256 only for vectors. Inputs and openings are public fixtures."""
from hashlib import sha256
from struct import pack
from params import A, D, HEIGHT, K, L, LEAVES, N, S, W, unrank

NONCE, DIGEST, WPRF, STEP, WPUB, XNODE, FPRF, FLEAF, FNODE, FJOIN = range(1, 11)


class Oracle:
    def __init__(self):
        self.calls = self.blocks = 0

    def H(self, tag, level, height, index, tree, data):
        raw = pack("<BBHIQ", tag, level, height, index, tree) + data
        raw += bytes(-len(raw) % 64)
        self.calls += 1
        self.blocks += len(raw)//64
        return sha256(raw).digest()

    def h(self, *args):
        return self.H(*args)[:N]


def split(n):
    return [n[i:i+N] for i in range(0, len(n), N)]


def digest(o, pk, randomizer, msg):
    z = o.H(DIGEST, 0, 0, 0, 0, pk + randomizer + msg)
    return [int.from_bytes(z[2*i:2*i+2], "little") for i in range(K)], (
        int.from_bytes(z[16:24], "little") % (1 << (D*HEIGHT)))


def wots(o, layer, leaf, *, sk=None, root=None, opening=None):
    """Compute a leaf and optionally capture a signature, or recover it from an opening."""
    suffixes = unrank(int.from_bytes(root, "little")) if root is not None else None
    ends, sig = [], []
    for j in range(L):
        stop = W-1-suffixes[j] if suffixes is not None else -1
        first = 0 if opening is None else stop
        v = o.h(WPRF, layer, 0, j, leaf, sk) if opening is None else opening[j]
        for p in range(first, W-1):
            if p == stop:
                sig.append(v)
            v = o.h(STEP, layer, p, j, leaf, v)
        if stop == W-1:
            sig.append(v)
        ends.append(v)
    return o.h(WPUB, layer, 0, 0, leaf, b"".join(ends)), sig


def merge(o, nodes, depth, pos, addr):
    path = []
    for h in range(1, depth+1):
        path.append(nodes[pos ^ 1])
        nodes = [o.h(*addr(h, i//2), nodes[i]+nodes[i+1]) for i in range(0, len(nodes), 2)]
        pos >>= 1
    return nodes[0], path


def climb(o, x, path, pos, addr):
    for h, sib in enumerate(path, 1):
        x = o.h(*addr(h, pos//2), sib+x if pos&1 else x+sib)
        pos >>= 1
    return x


def xa(layer, tree):
    return lambda h, i: (XNODE, layer, h, 0, (tree << (HEIGHT-h)) + i)


def fa(part, leaf):
    return lambda h, i: (FNODE, 0, h, (part<<A) | i, leaf)


def xmss_leaves(o, sk, layer, tree, pos=-1, root=None):
    leaves, ws = [], []
    for p in range(LEAVES):
        leaf, s = wots(o, layer, (tree<<HEIGHT)+p, sk=sk, root=root if p == pos else None)
        leaves.append(leaf)
        if p == pos:
            ws = s
    return leaves, ws


def keygen(o, sk):
    if len(sk) != 32:
        raise ValueError("secret length")
    leaves, _ = xmss_leaves(o, sk, D-1, 0)
    return merge(o, leaves, HEIGHT, 0, xa(D-1,0))[0]


def sign(o, sk, msg):
    if len(sk) != 32 or len(msg) != 32:
        raise ValueError("sign lengths")
    top, _ = xmss_leaves(o, sk, D-1, 0)
    pk, _ = merge(o, top, HEIGHT, 0, xa(D-1, 0))
    R = o.h(NONCE,0,0,0,0,sk+msg)
    inds, idx = digest(o, pk, R, msg)
    parts, roots = [R], []
    for part, target in enumerate(inds):
        leaves = []
        for j in range(1<<A):
            num = (part<<A) | j
            v = o.h(FPRF,0,0,num,idx,sk)
            if j == target:
                parts.append(v)
            leaves.append(o.h(FLEAF,0,0,num,idx,v))
        root, path = merge(o, leaves, A, target, fa(part,idx))
        roots.append(root)
        parts.extend(path)
    root = o.h(FJOIN,0,0,0,idx,b"".join(roots))
    for layer in range(D):
        pos, tree = idx % LEAVES, idx >> HEIGHT
        if layer == D-1:
            # The leaves used to bind the message digest are reused here.
            # Sign just the prefix of each selected chain.
            sig = []
            for j, rem in enumerate(unrank(int.from_bytes(root, "little"))):
                v = o.h(WPRF,layer,0,j,idx,sk)
                for p in range(W-1-rem):
                    v = o.h(STEP,layer,p,j,idx,v)
                sig.append(v)
            leaves = top
        else:
            leaves, sig = xmss_leaves(o, sk, layer, tree, pos, root)
        root, path = merge(o, leaves, HEIGHT, pos, xa(layer,tree))
        parts.extend(sig+path)
        idx = tree
    assert root == pk
    return b"".join(parts)


def verify(o, pk, msg, sig):
    if (len(pk), len(msg), len(sig)) != (N, 32, S):
        return False
    blocks = iter(split(sig))
    indices, idx = digest(o, pk, next(blocks), msg)
    roots = []
    for part, pos in enumerate(indices):
        x = o.h(FLEAF,0,0,(part<<A)|pos,idx,next(blocks))
        roots.append(climb(o,x,[next(blocks) for _ in range(A)],pos,fa(part,idx)))
    root = o.h(FJOIN,0,0,0,idx,b"".join(roots))
    for layer in range(D):
        pos, tree = idx % LEAVES, idx >> HEIGHT
        leaf, _ = wots(o, layer, idx, root=root, opening=[next(blocks) for _ in range(L)])
        root = climb(o,leaf,[next(blocks) for _ in range(HEIGHT)],pos,xa(layer,tree))
        idx = tree
    assert next(blocks,None) is None
    return root == pk
