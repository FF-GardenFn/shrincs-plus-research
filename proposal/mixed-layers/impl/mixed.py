"""Measured stateless SHRINCS research implementation (Python standard library).

    key, kg = keygen(MIXED, seeds48)       # key.pub is the 48-byte public key
    sig, work = sign(key, msg, ctx, opt_rand)
    accepted, blocks_used = verify(MIXED, key.pub, msg, sig, ctx)

kg.stateless is comparable to the paper; kg.total adds the companion root and the
suite's seed derivation. SigningWork.total and verify's count include the actual
message lengths: a valid MIXED signature costs 1,571 to verify when message plus
context is at most 53 bytes, 1,572 from 54 to 117 bytes, one more per further 64
bytes (as for the draft). Counts start after cached SHA-256 seed/HMAC pad blocks.
No trees are cached.

Suites. The signature carries no suite marker: both stateless suites begin with
the byte ff, and the draft's indicator byte has no free value. The verifier's
suite must be fixed outside the signature, by the key type or leaf version; today
the length alone happens to tell 5,131 (MIXED) from 5,777 (DRAFT) and from every
stateful length (548 to 4,619). One caller seed gives independent keys: DRAFT
splits the 48 bytes as the draft does; every other suite first expands them with
HKDF-SHA256 under its own label (derive_seeds), so no secret, public seed or root
is shared between suites.

Signing can fail. A MIXED signature searches up to 2**32 randomizers for the
message filter and up to 65,536 counters per fixed-sum layer; exhausting either
raises SearchExhausted and returns no signature. The study bounds the chance of
any such failure over a key's 2**40 signatures by about 2**-139.6 (reserve2,
lifetime abort exponent 139.598). DRAFT signing has no search and cannot fail so.
"""

from dataclasses import dataclass, field
from hashlib import sha256
from hmac import compare_digest, digest as hmac_sha256
from struct import Struct
from typing import Optional


N = 16
TAG = b'\xff'
_address = Struct('>BQBIII').pack
_steps = tuple(i.to_bytes(4, 'big') for i in range(255))
_SL_ROLES = (5, 0, 1)    # secret derivation, chain step, tip compression
_SF_ROLES = (21, 16, 17)
SL_WOTS_C_GRIND = 7       # local suite assignment; full 22-byte stateless address
_GRIND_PAD = bytes(8)     # as the draft's H_grind: 8 zero bytes before the counter


def _ceildiv(x, y):
    return (x + y - 1) // y


@dataclass(frozen=True)
class Layer:
    height: int
    bits: int
    target: Optional[int] = None  # None: WOTS-TW with checksum; integer: WOTS+C

    def __post_init__(self):
        if not 1 <= self.height <= 32 or not 1 <= self.bits <= 8:
            raise ValueError('invalid tree height or chain width')
        pad = self.message_chains * self.bits - 8*N
        maximum = self.message_chains * self.last_step - ((1 << pad) - 1)
        if self.target is not None and not 0 <= self.target <= maximum:
            raise ValueError('target outside the digit-sum range')

    @property
    def last_step(self):
        return (1 << self.bits) - 1

    @property
    def message_chains(self):
        return _ceildiv(8*N, self.bits)

    @property
    def chains(self):
        n = self.message_chains
        if self.target is None:
            n += _ceildiv((n * self.last_step).bit_length(), self.bits)
        return n


@dataclass(frozen=True)
class Parameters:
    name: str
    layers: tuple   # Layer objects, bottom first
    fors_height: int
    fors_count: int
    filter_bits: int
    # None: use the caller's 48 bytes as the draft does. Otherwise the HKDF-SHA256
    # info string of this suite's seed derivation; set one for every non-draft suite.
    seed_label: Optional[bytes] = None

    def __post_init__(self):
        if not 1 <= len(self.layers) <= 256 or self.tree_bits > 64:
            raise ValueError('layers do not fit stateless addresses')
        if not (1 <= self.fors_height <= 32 and
                1 <= self.fors_count <= 1 << (32 - self.fors_height)):
            raise ValueError('forest does not fit stateless addresses')
        if not 0 <= self.filter_bits <= (32 - self.route_bytes) * 8:
            raise ValueError('route and filter must fit one SHA-256 digest')

    @property
    def tree_bits(self):
        return sum(layer.height for layer in self.layers[1:])

    @property
    def route_bytes(self):
        return (_ceildiv(self.fors_count * self.fors_height, 8)
                + _ceildiv(self.tree_bits, 8) + _ceildiv(self.layers[0].height, 8))

    def layout(self):
        """Wire fields (name, byte length) in order. The filter has no wire field."""
        yield 'tag', 1
        yield 'R', N
        for k in range(self.fors_count):
            yield f'FORS[{k}].secret', N
            yield f'FORS[{k}].path', N * self.fors_height
        for i, layer in enumerate(self.layers):
            if layer.target is not None:
                yield f'L{i}.counter', 2
            yield f'L{i}.chains', N * layer.chains
            yield f'L{i}.path', N * layer.height

    @property
    def signature_bytes(self):
        return sum(size for _, size in self.layout())


DRAFT = Parameters('DRAFT', (Layer(9, 4),) * 5, 13, 10, 0)
MIXED = Parameters('MIXED', (Layer(8, 5, 483),) * 3 + (Layer(9, 4, 293),) * 2,
                   14, 9, 11, b'SHRINCS stateless mixed-5131 v1')


def blocks(n):
    """Padded SHA-256 blocks for n bytes after any complete cached blocks."""
    return (n + 72) // 64


class _Meter:
    """All counted hashes pass here, including unsuccessful searches."""
    def __init__(self, pk_prefix):
        self.pk_prefix = pk_prefix
        self.work = 0

    def hash(self, data):
        self.work += blocks(len(data))
        return sha256(data).digest()

    def after(self, prefix, data):
        self.work += blocks(len(data))
        h = prefix.copy()
        h.update(data)
        return h.digest()

    def tweak(self, address, data):
        return self.after(self.pk_prefix, address + data)[:N]


def _bound(pub, msg, ctx):
    if len(ctx) > 255:
        raise ValueError('context exceeds 255 bytes')
    return bytes((0, len(ctx))) + ctx + pub[2*N:] + msg


def _digest(meter, pub, r, payload):
    lead = r + pub[:N]
    inner = meter.hash(lead + pub[N:2*N] + payload)
    return meter.hash(lead + inner + bytes(4))


def _digits(data, bits, n):
    """Read MSB first; drop surplus low bits or pad missing low bits with zeros."""
    value = int.from_bytes(data, 'big')
    pad = bits * n - 8 * len(data)
    value = value << pad if pad >= 0 else value >> -pad
    mask = (1 << bits) - 1
    return [(value >> (bits * j)) & mask for j in reversed(range(n))]


def _route(p, dig):
    end = _ceildiv(p.fors_count * p.fors_height, 8)
    marks = _digits(dig[:end], p.fors_height, p.fors_count)
    split = end + _ceildiv(p.tree_bits, 8)
    tree = int.from_bytes(dig[end:split], 'big') % (1 << p.tree_bits)
    leaf = int.from_bytes(dig[split:p.route_bytes], 'big') % (1 << p.layers[0].height)
    positions = [(tree, leaf)]
    for layer in p.layers[1:]:
        tree, leaf = divmod(tree, 1 << layer.height)
        positions.append((tree, leaf))
    return marks, positions


def _gate(p, dig):
    start = p.route_bytes
    width = _ceildiv(p.filter_bits, 8)
    tail = int.from_bytes(dig[start:start + width], 'big')
    return tail >> (8 * width - p.filter_bits) == 0


class SearchExhausted(RuntimeError):
    """No signature was produced within the specified search budget.

    Honest MIXED signing raises this with probability about 2**-139.6 over a
    key's 2**40 signatures (the study's lifetime bound); it is a failure, never
    a weaker signature.
    """


def _message_search(meter, p, pub, payload, first_r):
    start = int.from_bytes(first_r, 'big')
    for i in range(1 << 32 if p.filter_bits else 1):
        r = ((start + i) % (1 << (8*N))).to_bytes(N, 'big')
        dig = _digest(meter, pub, r, payload)
        if not p.filter_bits or _gate(p, dig):
            return r, dig, i + 1
    raise SearchExhausted('message filter exhausted')


def _tw_word(layer, node):
    word = _digits(node, layer.bits, layer.message_chains)
    checksum = len(word) * layer.last_step - sum(word)
    return word + [(checksum >> (layer.bits * i)) & layer.last_step
                   for i in reversed(range(layer.chains - len(word)))]


def _grind_digits(meter, layer, addr, node, counter):
    """The counter's digits, unchecked: pk_seed || 0^48 || ADRS || node || 0^8 || counter."""
    return _digits(meter.tweak(addr, node + _GRIND_PAD + counter), layer.bits, layer.chains)


def _fixed_word(meter, layer, addr, node, counter):
    word = _grind_digits(meter, layer, addr, node, counter)
    return word if sum(word) == layer.target else None


def _grind_address(i, tree, leaf):
    return _address(i, tree, SL_WOTS_C_GRIND, leaf, 0, 0)


def _signing_word(meter, layer, i, tree, leaf, node):
    if layer.target is None:
        return b'', _tw_word(layer, node), 0
    addr = _grind_address(i, tree, leaf)
    for j in range(1 << 16):
        counter = j.to_bytes(2, 'big')
        word = _fixed_word(meter, layer, addr, node, counter)
        if word is not None:
            return counter, word, j + 1
    raise SearchExhausted(f'layer {i} counter exhausted')


def _advance(tweak, base, node, start, stop):
    for j in range(start, stop):
        node = tweak(base + _steps[j], node)
    return node


def _wots_leaf(tweak, secret, i, tree, leaf, chains, last, cuts, need_tip, roles):
    """Generate one leaf, emitting chain openings at cuts when requested."""
    prf, step, tip = roles
    openings, tips = [], []
    for j in range(chains):
        node = tweak(_address(i, tree, prf, leaf, j, 0), secret)
        base = _address(i, tree, step, leaf, j, 0)[:-4]
        cut = 0
        if cuts is not None:
            cut = cuts[j]
            node = _advance(tweak, base, node, 0, cut)
            openings.append(node)
        if need_tip:
            tips.append(_advance(tweak, base, node, cut, last))
    pk = tweak(_address(i, tree, tip, leaf, 0, 0), b''.join(tips)) if need_tip else None
    return b''.join(openings), pk


def _merkle(tweak, height, root_index, chosen, leaf_at, parent_address):
    """Depth-first traversal. Keep just the chosen siblings, indexed by height.

    A missing selected leaf propagates to the root without hashing that path.
    Absolute positions allow the same traversal to handle all FORS trees.
    """
    path = [None] * height if chosen is not None else []

    def visit(h, pos):
        if h == 0:
            return leaf_at(pos)
        left = visit(h - 1, 2 * pos)
        right = visit(h - 1, 2 * pos + 1)
        if chosen is not None and chosen >> h == pos:
            path[h-1] = left if (chosen >> (h-1)) & 1 else right
        if left is None or right is None:
            return None
        return tweak(parent_address(h, pos), left + right)

    root = visit(height, root_index)
    return b''.join(path), root


def _xmss(meter, secret, layer, i, tree, chosen, word, need_root):
    opening = b''
    chains, last = layer.chains, layer.last_step

    def leaf_at(leaf):
        nonlocal opening
        selected = leaf == chosen
        values, pk = _wots_leaf(meter.tweak, secret, i, tree, leaf, chains, last,
                                word if selected else None, need_root or not selected,
                                _SL_ROLES)
        if selected:
            opening = values
        return pk

    path, root = _merkle(meter.tweak, layer.height, 0, chosen, leaf_at,
                         lambda h, pos: _address(i, tree, 2, 0, h, pos))
    return opening + path, root


def _forest(meter, p, secret, tree, leaf, marks):
    parts, roots = [], []

    def address(h, pos):
        return _address(0, tree, 3, leaf, h, pos)

    def leaf_at(pos):
        sk = meter.tweak(_address(0, tree, 6, leaf, 0, pos), secret)
        if pos == chosen:
            parts.append(sk)
        return meter.tweak(address(0, pos), sk)

    for k, mark in enumerate(marks):
        chosen = (k << p.fors_height) + mark
        path, root = _merkle(meter.tweak, p.fors_height, k, chosen, leaf_at, address)
        parts.append(path)
        roots.append(root)
    pk = meter.tweak(_address(0, tree, 4, leaf, 0, 0), b''.join(roots))
    return b''.join(parts), pk


@dataclass(frozen=True)
class SigningKey:
    params: Parameters
    pub: bytes
    _secret: bytes = field(repr=False)
    _prefix: object = field(repr=False)
    _ipad: object = field(repr=False)
    _opad: object = field(repr=False)


@dataclass(frozen=True)
class KeygenWork:
    stateless: int
    companion: int
    derivation: int = 0   # the suite's seed expansion, every compression counted

    @property
    def total(self):
        return self.stateless + self.companion + self.derivation


def _hmac_blocks(message_bytes):
    # Uncached HMAC-SHA256 with a key of at most 64 bytes: both pad blocks counted.
    return 1 + blocks(message_bytes) + 1 + blocks(32)


def derive_seeds(params, seeds):
    """Return (sk_seed || sk_prf || pk_seed, compressions) for this suite.

    DRAFT (seed_label None) returns the caller's bytes unchanged. Otherwise
    HKDF-SHA256 (RFC 5869): salt empty (HashLen zeros), IKM the caller's 48 bytes,
    info the suite's label, L = 48.
    """
    if len(seeds) != 3*N:
        raise ValueError('expected 48 bytes: sk_seed, sk_prf, pk_seed')
    if params.seed_label is None:
        return seeds, 0
    info = params.seed_label
    prk = hmac_sha256(bytes(32), seeds, 'sha256')
    t1 = hmac_sha256(prk, info + b'\x01', 'sha256')
    t2 = hmac_sha256(prk, t1 + info + b'\x02', 'sha256')
    work = (_hmac_blocks(len(seeds)) + _hmac_blocks(len(info) + 1)
            + _hmac_blocks(32 + len(info) + 1))
    return (t1 + t2)[:3*N], work


def keygen(params, seeds):
    """Derive a signing key and return each component's measured block count."""
    material, derivation = derive_seeds(params, seeds)
    sk, prf_key, pk_seed = material[:N], material[N:2*N], material[2*N:]
    prefix = sha256(pk_seed + bytes(64-N))
    padded = prf_key.ljust(64, b'\0')
    ipad = sha256(bytes(c ^ 0x36 for c in padded))
    opad = sha256(bytes(c ^ 0x5c for c in padded))
    meter = _Meter(prefix)
    top = len(params.layers) - 1
    _, sl_root = _xmss(meter, sk, params.layers[top], top, 0, None, None, True)
    sl_blocks = meter.work
    # Unbalanced depth-zero stateful companion, as in stateless.py.
    _, sf_root = _wots_leaf(meter.tweak, sk, 255, 0, 0, 32, 15, None, True, _SF_ROLES)
    key = SigningKey(params, pk_seed + sl_root + sf_root, sk, prefix, ipad, opad)
    return key, KeygenWork(sl_blocks, meter.work - sl_blocks, derivation)


@dataclass(frozen=True)
class SigningWork:
    total: int
    prf_blocks: int
    digest_blocks: int
    forest_blocks: int
    layer_blocks: tuple   # includes the corresponding counter search
    filter_trials: int    # digest draws, including success (one for DRAFT)
    layer_trials: tuple   # zero for WOTS-TW; otherwise includes success


def sign(key, msg, ctx=b'', opt_rand=None):
    """Sign using only key, caller message/context and optional 16-byte randomness.

    Raises SearchExhausted if a search runs out (see the module notes).
    """
    p, pub = key.params, key.pub
    opt = pub[:N] if opt_rand is None else opt_rand
    if len(opt) != N:
        raise ValueError('opt_rand must be 16 bytes')
    payload = _bound(pub, msg, ctx)
    meter = _Meter(key._prefix)
    inner = meter.after(key._ipad, opt + payload)
    first = meter.after(key._opad, inner)[:N]
    prf_cost = meter.work
    r, dig, trials = _message_search(meter, p, pub, payload, first)
    digest_cost = meter.work - prf_cost
    marks, positions = _route(p, dig)
    prev = meter.work
    proof, node = _forest(meter, p, key._secret, *positions[0], marks)
    forest_cost = meter.work - prev
    parts = [TAG, r, proof]
    searches, costs = [], []
    for i, (layer, (tree, leaf)) in enumerate(zip(p.layers, positions)):
        prev = meter.work
        ctr, word, draws = _signing_word(meter, layer, i, tree, leaf, node)
        cert, node = _xmss(meter, key._secret, layer, i, tree, leaf, word,
                           need_root=i + 1 < len(p.layers))
        parts.extend((ctr, cert))
        searches.append(draws)
        costs.append(meter.work - prev)
    return b''.join(parts), SigningWork(meter.work, prf_cost, digest_cost, forest_cost,
                                        tuple(costs), trials, tuple(searches))


def _ascend(tweak, node, pos, height, read, address):
    for h in range(1, height + 1):
        sibling = read(N)
        pair = sibling + node if pos & 1 else node + sibling
        pos >>= 1
        node = tweak(address(h, pos), pair)
    return node


def verify(params, pub, msg, sig, ctx=b''):
    """Return (accepted, actual padded blocks). Invalid inputs can reject early."""
    p = params
    if (len(pub) != 3*N or len(ctx) > 255 or len(sig) != p.signature_bytes
            or sig[:1] != TAG):
        return False, 0
    meter = _Meter(sha256(pub[:N] + bytes(64-N)))
    dig = _digest(meter, pub, sig[1:1+N], _bound(pub, msg, ctx))
    if not _gate(p, dig):
        return False, meter.work
    marks, positions = _route(p, dig)
    cursor = 1 + N

    def read(n):
        nonlocal cursor
        start = cursor
        cursor += n
        return sig[start:cursor]

    tree, leaf = positions[0]

    def forest_address(h, pos):
        return _address(0, tree, 3, leaf, h, pos)

    roots = []
    for k, mark in enumerate(marks):
        pos = (k << p.fors_height) + mark
        node = meter.tweak(forest_address(0, pos), read(N))
        roots.append(_ascend(meter.tweak, node, pos, p.fors_height, read, forest_address))
    node = meter.tweak(_address(0, tree, 4, leaf, 0, 0), b''.join(roots))
    for i, (layer, (tree, leaf)) in enumerate(zip(p.layers, positions)):
        if layer.target is None:
            word = _tw_word(layer, node)
        else:
            word = _fixed_word(meter, layer, _grind_address(i, tree, leaf), node, read(2))
            if word is None:
                return False, meter.work
        tips = []
        for j, start in enumerate(word):
            base = _address(i, tree, 0, leaf, j, 0)[:-4]
            tips.append(_advance(meter.tweak, base, read(N), start, layer.last_step))
        node = meter.tweak(_address(i, tree, 1, leaf, 0, 0), b''.join(tips))
        node = _ascend(meter.tweak, node, leaf, layer.height, read,
                       lambda h, pos: _address(i, tree, 2, 0, h, pos))
    assert cursor == len(sig)
    return compare_digest(node, pub[N:2*N]), meter.work
