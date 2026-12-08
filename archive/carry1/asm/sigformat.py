"""Reference of the signature wire formats: the leader's 2,881 bytes (#418) and Carry1's 2,874 bytes.

The leader's format (`Bgs4/Params.lean`, `SigPack.lean`, `SigUnpack.lean`): 180 wire nodes. Node i is held in
memory as three dwords (lo0, lo1, hi) at NARR + 32 i, x = lo0 + 2^64 lo1 + 2^128 hi:
  i = 0..12   HT step-1 slots      x < 150 * 2^121   raw lo 121 bits, hi digit x >> 121 (radix 150)
  i = 13      R                    x < 2^97          raw 97 bits, no digit
  i = 14..138 chain nodes          x < 69 * 2^122    raw lo 122 bits, hi digit x >> 122 (radix 69)
  i = 139..179 Merkle nodes        x < 69 * 2^121    raw lo 121 bits, hi digit x >> 121 (radix 69)
Node 179 is Merkle slot 40 = auth[3][8]. The signature is read as one little-endian integer (bit p = byte p >> 3,
bit p & 7). Bits [0, SMALL) hold SMALL = the mixed-radix number with digits, least significant first: the four
HT counters, the hi digits of nodes 0..12, then of nodes 14..179. From bit SMALL the raw fields of nodes 0..178 in
order, then node 179's field; then the pad.

Leader: counters mod 402,717 (radix 402,717 each); node 179 sends (x >> 16) mod 2^105 raw and x >> 121 as its
radix-69 digit (its low 16 bits ride in the message gate); SMALL 1,183 bits, raw 21,865, no pad: 2,881 bytes.

Carry1 (`../SPEC.md` second version, the lead's layout of stage 2): counters in full, radices htMaxCtr =
1,208,151, 1,208,151, 1,136,753, 1,136,753; node 179: with y = x >> 16 (< 69 * 2^105), r = y mod 2^42 = node
bits 16..57 is sent raw (42 bits), q = y >> 42 = x >> 58 (< 69 * 2^63) is q = d0 + T0 (d1 + T1 (d2 + T2 (d3 +
T3 sq))) with T = (58099, 58099, 54666, 54666): d_l rides in layer l's digest, sq (< 64) is node 179's SMALL
digit, radix 64. SMALL 1,189 bits (38 limbs of 32 bits, the top limb 5 bits), raw 21,802 bits, one pad bit (bit
22,991) that must be zero: 2,874 bytes. The verifier recomposes q and rejects q >= 69 * 2^63; the node is then
gate16 | r << 16 | q << 58.
"""

NODES, R_NODE, GC_NODE = 180, 13, 179
T = (58099, 58099, 54666, 54666)
P_T = T[0] * T[1] * T[2] * T[3]
Q_LIMIT = 69 << 63
HT_MAXCTR = (1208151, 1208151, 1136753, 1136753)
OLD_CTR_RADIX = 402717
GATE_BITS, R42 = 16, 42
NARR, CTRS = 0x3000, 0x1350


def kind(i):
    return "slot" if i < 13 else "R" if i == 13 else "chain" if i < 139 else "merkle"


def lo_bits(i):
    return {"slot": 121, "R": 97, "chain": 122, "merkle": 121}[kind(i)]


def hi_radix(i):
    return {"slot": 150, "chain": 69, "merkle": 69}[kind(i)]


class Fmt:
    def __init__(self, new):
        self.new = new
        self.S = 2874 if new else 2881
        self.ctr_radix = HT_MAXCTR if new else (OLD_CTR_RADIX,) * 4
        self.radices = list(self.ctr_radix) + [hi_radix(i) for i in range(NODES) if i != R_NODE]
        if new:
            self.radices[-1] = 64                       # node 179's digit is sq
        prod = 1
        for r in self.radices:
            prod *= r
        self.prod = prod
        self.small_bits = (prod - 1).bit_length()
        self.gc_raw = R42 if new else 105
        self.raw_bits = sum(lo_bits(i) for i in range(GC_NODE)) + self.gc_raw
        self.end = self.small_bits + self.raw_bits
        self.pad = 8 * self.S - self.end
        assert (self.small_bits, self.raw_bits, self.pad) == ((1189, 21802, 1) if new else (1183, 21865, 0))

    def raw_pos(self, i):
        return self.small_bits + sum(lo_bits(j) for j in range(i))


OLD, NEW = Fmt(False), Fmt(True)


# ---- node split (Carry1) ------------------------------------------------------------------------------------------
def split(x):
    """x (node 179, < 69 * 2^121) -> (gate16, r, (d0, d1, d2, d3), sq)."""
    assert 0 <= x < 69 << 121
    gate, r, q = x & 0xFFFF, (x >> 16) & ((1 << R42) - 1), x >> 58
    ds = []
    for t in T:
        ds.append(q % t)
        q //= t
    assert q < 64
    return gate, r, tuple(ds), q


def recompose(gate, r, ds, sq):
    """The verifier's splice: node or None (q >= 69 * 2^63). Digits are below their radices by construction."""
    assert gate < 1 << 16 and r < 1 << R42 and all(d < t for d, t in zip(ds, T)) and sq < 64
    q = sq
    for d, t in zip(reversed(ds), reversed(T)):
        q = q * t + d
    if q >= Q_LIMIT:
        return None
    return gate | (r << 16) | (q << 58)


def target_digits(x):
    return split(x)[2]


# ---- memory views ------------------------------------------------------------------------------------------------
def narr_nodes(blob):
    """NARR dump (180 x 32 bytes) -> list of node integers."""
    out = []
    for i in range(NODES):
        lo0, lo1, hi = (int.from_bytes(blob[32 * i + 8 * k:32 * i + 8 * k + 8], "little") for k in range(3))
        out.append(lo0 | lo1 << 64 | hi << 128)
    return out


def ctrs(blob):
    """CTRS dump from 0x1350 (at least 40 bytes) -> the four counters CTRS[1..4]."""
    return [int.from_bytes(blob[8 * (l + 1):8 * (l + 2)], "little") for l in range(4)]


# ---- encode / decode --------------------------------------------------------------------------------------------
def digits_of(fmt, nodes, counters):
    ds = [c % fmt.ctr_radix[l] if not fmt.new else c for l, c in enumerate(counters)]
    for i in range(NODES):
        if i == R_NODE:
            continue
        if i == GC_NODE and fmt.new:
            ds.append(split(nodes[i])[3])
        else:
            ds.append(nodes[i] >> lo_bits(i))
    for d, r in zip(ds, fmt.radices):
        assert 0 <= d < r, (d, r)
    return ds


def encode(fmt, nodes, counters):
    """The signer's output from its full nodes (NARR) and counters (CTRS[1..4]; the leader's are stored mod
    402,717, Carry1's in full)."""
    ds = digits_of(fmt, nodes, counters)
    small = 0
    for d, r in zip(reversed(ds), reversed(fmt.radices)):
        small = small * r + d
    v = small
    for i in range(GC_NODE):
        v |= (nodes[i] & ((1 << lo_bits(i)) - 1)) << fmt.raw_pos(i)
    v |= ((nodes[GC_NODE] >> 16) & ((1 << fmt.gc_raw) - 1)) << fmt.raw_pos(GC_NODE)
    assert v < 1 << fmt.end
    return v.to_bytes(fmt.S, "little")


def decode(fmt, sig):
    """Parse a signature: None on a nonzero final quotient or a set pad bit; else dict(counters, digits, wire nodes
    (node 179 = its raw field << 16, the verifier's view before the gate and digit splices), sq)."""
    assert len(sig) == fmt.S
    v = int.from_bytes(sig, "little")
    small = v & ((1 << fmt.small_bits) - 1)
    ds = []
    for r in fmt.radices:
        ds.append(small % r)
        small //= r
    if small:
        return None
    if fmt.pad and v >> fmt.end:
        return None
    counters, hid = ds[:4], ds[4:]
    nodes, k = [], 0
    for i in range(GC_NODE):
        lo = (v >> fmt.raw_pos(i)) & ((1 << lo_bits(i)) - 1)
        if i == R_NODE:
            nodes.append(lo)
        else:
            nodes.append(lo | hid[k] << lo_bits(i))
            k += 1
    raw = (v >> fmt.raw_pos(GC_NODE)) & ((1 << fmt.gc_raw) - 1)
    if fmt.new:
        nodes.append(raw << 16)
        sq = hid[k]
    else:
        nodes.append(raw << 16 | hid[k] << 121)
        sq = None
    return dict(counters=counters, nodes=nodes, sq=sq, hidig=hid)


def small_value(fmt, sig):
    return int.from_bytes(sig, "little") & ((1 << fmt.small_bits) - 1)


def with_small(fmt, sig, small):
    """sig with its SMALL field replaced (raw fields and pad kept)."""
    assert 0 <= small < 1 << fmt.small_bits
    v = int.from_bytes(sig, "little")
    v = (v >> fmt.small_bits << fmt.small_bits) | small
    return v.to_bytes(fmt.S, "little")


def digit_weight(fmt, idx):
    w = 1
    for r in fmt.radices[:idx]:
        w *= r
    return w


def self_test():
    import random
    rng = random.Random(5)
    assert (P_T * 64 > Q_LIMIT) and (Q_LIMIT - 1) // P_T == 63
    for _ in range(2000):
        x = rng.randrange(69 << 121)
        g, r, ds, sq = split(x)
        assert recompose(g, r, ds, sq) == x
    # every (digits, sq) recomposes to a node or is rejected exactly when q >= 69 * 2^63
    for _ in range(2000):
        ds = tuple(rng.randrange(t) for t in T)
        sq = rng.choice([63, rng.randrange(64)])
        q = sq
        for d, t in zip(reversed(ds), reversed(T)):
            q = q * t + d
        assert (recompose(0, 0, ds, sq) is None) == (q >= Q_LIMIT)
    for fmt in (OLD, NEW):
        nodes = [rng.randrange(150 << 121) for _ in range(13)] + [rng.randrange(1 << 97)] + \
                [rng.randrange(69 << 122) for _ in range(125)] + [rng.randrange(69 << 121) for _ in range(41)]
        counters = [rng.randrange(r) for r in fmt.ctr_radix]
        sig = encode(fmt, nodes, counters)
        d = decode(fmt, sig)
        assert d["counters"] == counters
        assert d["nodes"][:GC_NODE] == nodes[:GC_NODE]
        g, r, ds, sq = split(nodes[GC_NODE])
        if fmt.new:
            assert d["nodes"][GC_NODE] == r << 16 and d["sq"] == sq
            assert recompose(g, r, ds, d["sq"]) == nodes[GC_NODE]
        else:
            assert d["nodes"][GC_NODE] == nodes[GC_NODE] >> 16 << 16
    print(f"old: SMALL {OLD.small_bits} + raw {OLD.raw_bits} + pad {OLD.pad} = {8 * OLD.S}; new: SMALL "
          f"{NEW.small_bits} + raw {NEW.raw_bits} + pad {NEW.pad} = {8 * NEW.S}")
    print("SIGFORMAT SELF-TESTS PASSED")


if __name__ == "__main__":
    self_test()
