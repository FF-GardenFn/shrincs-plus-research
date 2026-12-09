"""Independent implementation of the draft's stateless branch. Public test code.

All positions are big endian. Tree construction works a row at a time; verification
only ascends the supplied branches. No code or parameter loader from the draft.
"""
from hashlib import sha256
from hmac import compare_digest, new as mac
from struct import Struct

N, H, D, A, K = 16, 9, 5, 13, 10
WOTS = 35 * N
CERT = WOTS + H * N
SIZE = 1 + N + K * (1 + A) * N + D * CERT
TAG = b'\xff'
ADDRESS = Struct('>BQBIII').pack
U32 = Struct('>I').pack
STEPS = tuple(map(U32, range(16)))
MASK = (1 << H) - 1


def blocks(n):
    return (n + 72) // 64  # padded SHA256 blocks after any complete cached blocks


class Tweak:
    def __init__(self, seed, metered=False):
        self.prefix = sha256(seed + bytes(48))
        self.metered = metered
        self.work = 0

    def __call__(self, address, data):
        v = self.prefix.copy()
        v.update(address + data)
        if self.metered:
            self.work += blocks(len(address) + len(data))
        return v.digest()[:N]


def bound(pub, msg, ctx):
    return bytes((0, len(ctx))) + ctx + pub[32:] + msg


def digest(pub, randomness, payload, meter=None):
    lead = randomness + pub[:N]
    inner = lead + pub[N:2*N] + payload
    outer = lead + sha256(inner).digest() + bytes(4)
    if meter is not None:
        meter.work += blocks(len(inner)) + blocks(len(outer))
    return sha256(outer).digest()


def indices(dig):
    # The forest's 130 bits are left aligned; the two address fields are
    # rounded separately, big endian, with unused HIGH bits discarded.
    forest = int.from_bytes(dig[:17], 'big') >> 6
    marks = [(forest >> (A * j)) & ((1 << A) - 1) for j in reversed(range(K))]
    tree = int.from_bytes(dig[17:22], 'big') & ((1 << 36) - 1)
    leaf = int.from_bytes(dig[22:24], 'big') & MASK
    return marks, tree, leaf


def top(dig, depth):
    return (int.from_bytes(dig[17:22], 'big') & ((1 << 36) - 1)) >> (36 - H * depth)


def word(node):
    digits = [d for octet in node for d in divmod(octet, 16)]
    check = 32 * 15 - sum(digits)
    return digits + [check >> 8, (check >> 4) & 15, check & 15]


def chain(tweak, base, node, start, end):
    for s in range(start, end):
        node = tweak(base + STEPS[s], node)
    return node


def climb(tweak, frame, offset, row, chosen):
    """Return (proof, root); None on the selected path means root not needed."""
    proof = []
    height = 0
    while len(row) > 1:
        if chosen is not None:
            proof.append(row[chosen ^ 1])
            chosen //= 2
        height += 1
        offset //= 2
        parents = []
        for j in range(0, len(row), 2):
            left, right = row[j:j+2]
            parents.append(None if left is None or right is None
                           else tweak(frame(height, offset + j//2), left + right))
        row = parents
    return b''.join(proof), row[0]


class Signer:
    def __init__(self, seeds):
        if len(seeds) != 48:
            raise ValueError('three seeds required')
        self.secret = seeds[:N]
        self.random_key = mac(seeds[N:2*N], digestmod='sha256')
        self.tweak = Tweak(seeds[2*N:])
        _, root = self.xmss(D-1, 0, None, None, True)
        # The companion root is real: the unbalanced depth-zero structure.
        # Its only leaf is the WOTS+C public key at (height 255, index 0).
        tips = []
        for j in range(32):
            secret = self.tweak(ADDRESS(255, 0, 21, 0, j, 0), self.secret)
            tips.append(chain(self.tweak, ADDRESS(255, 0, 16, 0, j, 0)[:-4], secret, 0, 15))
        companion = self.tweak(ADDRESS(255, 0, 17, 0, 0, 0), b''.join(tips))
        self.pub = seeds[2*N:] + root + companion

    def trial(self, opt_rand, payload):
        prf = self.random_key.copy()
        prf.update(opt_rand + payload)
        r = prf.digest()[:N]
        return r, digest(self.pub, r, payload)

    def forest(self, marks, tree, leaf):
        fhash = self.tweak
        def frame(h, pos):
            return ADDRESS(0, tree, 3, leaf, h, pos)
        records, roots = [], []
        for group, mark in enumerate(marks):
            offset = group << A
            row = []
            for i in range(1 << A):
                j = offset + i
                secret = fhash(ADDRESS(0, tree, 6, leaf, 0, j), self.secret)
                if i == mark:
                    records.append(secret)
                row.append(fhash(frame(0, j), secret))
            path, root = climb(fhash, frame, offset, row, mark)
            records.append(path)
            roots.append(root)
        return b''.join(records), fhash(ADDRESS(0, tree, 4, leaf, 0, 0), b''.join(roots))

    def xmss(self, layer, tree, chosen, node, need_root):
        fhash = self.tweak
        cuts = word(node) if chosen is not None else None
        opening, row = [], []
        for leaf in range(1 << H):
            tips = []
            use_tips = need_root or leaf != chosen
            for j in range(35):
                secret = fhash(ADDRESS(layer, tree, 5, leaf, j, 0), self.secret)
                base = ADDRESS(layer, tree, 0, leaf, j, 0)[:-4]
                start = cuts[j] if leaf == chosen else 0
                value = chain(fhash, base, secret, 0, start)
                if leaf == chosen:
                    opening.append(value)
                if use_tips:
                    tips.append(chain(fhash, base, value, start, 15))
            row.append(fhash(ADDRESS(layer, tree, 1, leaf, 0, 0), b''.join(tips)) if use_tips else None)
        path, root = climb(fhash, lambda h, p: ADDRESS(layer, tree, 2, 0, h, p), 0, row, chosen)
        return b''.join(opening) + path, root

    def _finish(self, candidate):
        # Internal handoff only: an external caller must never supply a digest,
        # R, target prefix, or a child root to be signed.
        randomness, dig = candidate
        marks, tree, leaf = indices(dig)
        opening, node = self.forest(marks, tree, leaf)
        parts = [TAG, randomness, opening]
        for layer in range(D):
            cert, node = self.xmss(layer, tree, leaf, node, layer < D-1)
            parts.append(cert)
            tree, leaf = tree >> H, tree & MASK
        return b''.join(parts)

    def sign(self, msg, ctx=b'', opt_rand=None):
        opt = self.pub[:N] if opt_rand is None else opt_rand
        if len(opt) != N:
            raise ValueError('opt_rand length')
        return self._finish(self.trial(opt, bound(self.pub, msg, ctx)))


def verify(pub, msg, sig, ctx=b''):
    """Unchanged stateless check; (accepted, actual padded blocks beyond midstates)."""
    if len(pub) != 48 or len(ctx) > 255 or len(sig) != SIZE or sig[:1] != TAG:
        return False, 0
    t = Tweak(pub[:N], metered=True)
    marks, tree, leaf = indices(digest(pub, sig[1:17], bound(pub, msg, ctx), t))
    cursor = 17

    def take():
        nonlocal cursor
        cursor += N
        return sig[cursor-N:cursor]

    def step(address, pos, current):
        other = take()
        return t(address, other + current if pos & 1 else current + other)

    roots = []
    for k, mark in enumerate(marks):
        pos = (k << A) + mark
        current = t(ADDRESS(0, tree, 3, leaf, 0, pos), take())
        for height in range(1, A + 1):
            current = step(ADDRESS(0, tree, 3, leaf, height, pos >> 1), pos, current)
            pos >>= 1
        roots.append(current)
    current = t(ADDRESS(0, tree, 4, leaf, 0, 0), b''.join(roots))
    for layer in range(D):
        tips = []
        for j, advance in enumerate(word(current)):
            base = ADDRESS(layer, tree, 0, leaf, j, 0)[:-4]
            tips.append(chain(t, base, take(), advance, 15))
        current = t(ADDRESS(layer, tree, 1, leaf, 0, 0), b''.join(tips))
        pos = leaf
        for height in range(1, H + 1):
            current = step(ADDRESS(layer, tree, 2, 0, height, pos >> 1), pos, current)
            pos >>= 1
        leaf, tree = tree & MASK, tree >> H
    assert cursor == len(sig)
    return compare_digest(current, pub[N:2*N]), t.work
