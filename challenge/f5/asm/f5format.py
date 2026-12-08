"""D6: Python reference of the accepted leader's (F5_2871) signature format and layer digest decoder.

Format: `F5_2871/Wire.lean` (`encodeSig`, `decodeSigParts`, `decodeMerkleNode`, `sigChainNode`, `sigMerkleNode`,
`sigQuint`) over the structure of `Spec.lean` (`Sig`). Digest decoder: `DigitsCarry.lean` (`carryDigit`,
`extractDigitC`, `payloadC`, `wotsValidC`, `wotsAcceptC`, `carryTarget`, `carryClear`, `carrySplice`) on
`Requests.lean` `merkleWords` (`lo = w0`, `hi = (w1 & (2^61 - 1)) + quintOf * 2^61`, `quintOf = (w2 % 5 + w3 % 5)
% 5`). Layer parameters: `Digits.lean` and `DigitsCarry.lean` (htH, htN, htL, htW, htLLo, htLHi, htTargetSum,
htCtrBits, htCtrCap, htR, htQ1, htP) and `Spec.lean` (htShift); `self_test` checks them against the image's data
table (rodata layer rows, 128 bytes each).

The signature is read as one little-endian integer of 2,871 bytes (`Bytes` in Lean). Nodes are (lo64, hi, quint):
NodeC hi is 62 bits, NodeM hi 61 bits.

    python3 -B f5format.py          self-tests; last line F5FORMAT SELF-TESTS PASSED
"""
import hashlib, random
from dataclasses import dataclass, field
from pathlib import Path

S = 2871
N_CHAIN, N_MERKLE, N_NODES, N_QUINTS = 136, 42, 178, 179
TOP_BITS = 224
TAIL_LIMIT = 5 ** N_QUINTS << TOP_BITS
CHAIN_BITS, MERKLE_BITS, MID_BITS, TAIL_BITS = 0, 16320, 20960, 22328     # bit offsets of the four regions
CHAIN_LO_BYTES, MERKLE_LO_BYTES, MID_BYTES, TAIL_BYTES = 2040, 580, 171, 80
CARRIED = {5: 13, 15: 14, 25: 13, 34: 11}        # merkle slot -> P (auth[l][0] of layers 0..3)
M64 = (1 << 64) - 1

# Per layer: Digits.lean / DigitsCarry.lean / Spec.lean (htShift). cbase / mbase: first chain / merkle slot.
LAYERS = [
    dict(h=10, N=1024, L=23, w=36, lLo=11, lHi=12, S=419, P=13, R=128, Q1=64, shift=0, cbits=23, cap=2 ** 23, cbase=49, mbase=5),
    dict(h=10, N=1024, L=22, w=42, lLo=10, lHi=12, S=494, P=14, R=1024, Q1=16, shift=10, cbits=24, cap=2 ** 24, cbase=72, mbase=15),
    dict(h=9, N=512, L=21, w=52, lLo=11, lHi=10, S=588, P=13, R=2, Q1=4096, shift=20, cbits=23, cap=5 * 2 ** 20, cbase=94, mbase=25),
    dict(h=8, N=256, L=20, w=69, lLo=9, lHi=11, S=808, P=11, R=512, Q1=4, shift=29, cbits=21, cap=2 ** 21, cbase=115, mbase=34),
]
for _p in LAYERS:
    _p["lHiC"] = _p["lHi"] - 1
    _p["limLo"] = _p["w"] ** _p["lLo"]
    _p["limHiC"] = _p["w"] ** _p["lHiC"]
    _p["verify_chains"] = _p["L"] * (_p["w"] - 1) - _p["S"]


# ---------------------------------------------------------------- field names (Wire.lean sigChainNode / sigMerkleNode)

def chain_field(i):
    if i < 4: return f"bgs0[{i}]"
    if i < 20: return f"bgsHi[{(i - 4) // 4}][{(i - 4) % 4}]"
    if i == 20: return "bgs5.guard"
    if i < 25: return f"bgs5.edges[{i - 21}]"
    if i < 45: return f"bgsLo[{(i - 25) // 4}][{(i - 25) % 4}]"
    if i == 45: return "bgsL.guard"
    if i < 49: return f"bgsL.edges[{i - 46}]"
    for l in (3, 2, 1, 0):
        if i >= LAYERS[l]["cbase"] and i < LAYERS[l]["cbase"] + LAYERS[l]["L"]:
            return f"ht[{l}].wots[{i - LAYERS[l]['cbase']}]"
    assert i == 135
    return "uPath0"


def merkle_field(j):
    if j < 5: return f"uPath[{j}]"
    for l in (3, 2, 1, 0):
        if j >= LAYERS[l]["mbase"]:
            return f"ht[{l}].auth[{j - LAYERS[l]['mbase']}]"


def _merkle_layout():
    """[(lo_bit, lo_width, mid_bit, mid_width)] per merkle slot, offsets inside merkleLo (4,640) and mMid (559)."""
    out, lo, mid = [], 0, 0
    for j in range(N_MERKLE):
        if j in CARRIED:
            P = CARRIED[j]
            out.append((lo, 96, mid, 29 - P)); lo += 96; mid += 29 - P
        else:
            out.append((lo, 112, mid, 13)); lo += 112; mid += 13
    assert (lo, mid) == (4640, 559)
    return out


MERKLE_LAYOUT = _merkle_layout()


@dataclass
class Sig:
    chain: list                 # 136 (lo64, hi62, q)
    merkle: list                # 42 (lo64, hi61, q); carried slots have their low P bits zero
    salt: int                   # 129 bits
    ctr: list                   # 4 counters (23, 24, 23, 21 bits; ctr2 < 5 * 2^20 on any decoded signature)
    valid: bool = True          # tail < TAIL_LIMIT
    extra: dict = field(default_factory=dict)


def _bits(x, off, n):
    return (x >> off) & ((1 << n) - 1)


def decode(raw):
    """Wire.lean decodeSig: never fails; an out-of-range tail gives valid = False (fields as Lean computes them)."""
    assert len(raw) == S
    R = int.from_bytes(raw, "little")
    chainLo, merkleLo = _bits(R, CHAIN_BITS, 16320), _bits(R, MERKLE_BITS, 4640)
    midLo, tail = _bits(R, MID_BITS, 1368), _bits(R, TAIL_BITS, 640)
    valid = tail < TAIL_LIMIT
    qNat, topNat = tail % 5 ** N_QUINTS, tail // 5 ** N_QUINTS
    top = topNat & ((1 << TOP_BITS) - 1)                    # BitVec.ofNat 224
    remMid, salt = _bits(top, 0, 7), _bits(top, 7, 129)
    c0, c1, c2lo, c3 = _bits(top, 136, 23), _bits(top, 159, 24), _bits(top, 183, 20), _bits(top, 203, 21)
    c2hi = (qNat // 5 ** N_NODES) % 5
    c2 = (c2lo + (c2hi << 20)) & ((1 << 23) - 1)
    allMid = midLo | (remMid << 1368)
    cMid, mMid = _bits(allMid, 0, 816), _bits(allMid, 816, 559)
    quint = lambda k: (qNat // 5 ** k) % 5
    chain = []
    for i in range(N_CHAIN):
        lo120, mid6 = _bits(chainLo, 120 * i, 120), _bits(cMid, 6 * i, 6)
        chain.append((lo120 & M64, (mid6 << 56) | (lo120 >> 64), quint(i)))
    merkle = []
    for j, (lb, lw, mb, mw) in enumerate(MERKLE_LAYOUT):
        q = quint(N_CHAIN + j)
        if j in CARRIED:
            P = CARRIED[j]
            v125 = ((_bits(mMid, mb, mw) << 96 | _bits(merkleLo, lb, 96)) << P) & ((1 << 125) - 1)
            merkle.append((v125 & M64, v125 >> 64, q))
        else:
            lo112, mid13 = _bits(merkleLo, lb, 112), _bits(mMid, mb, 13)
            merkle.append((lo112 & M64, (mid13 << 48) | (lo112 >> 64), q))
    return Sig(chain, merkle, salt, [c0, c1, c2, c3], valid,
               extra=dict(tail=tail, remMid=remMid, quint178=quint(178)))


def encode(sig):
    """Wire.lean encodeSig; asserts the preconditions of decode_encode (cleared carry, counters in bounds)."""
    assert len(sig.chain) == N_CHAIN and len(sig.merkle) == N_MERKLE
    for l, p in enumerate(LAYERS):
        assert 0 <= sig.ctr[l] < p["cap"], (l, sig.ctr[l])
    assert 0 <= sig.salt < 1 << 129
    chainLo = cMid = 0
    for i, (lo, hi, q) in enumerate(sig.chain):
        assert lo >> 64 == 0 and hi >> 62 == 0 and 0 <= q < 5, i
        chainLo |= (lo | (hi & ((1 << 56) - 1)) << 64) << (120 * i)
        cMid |= (hi >> 56) << (6 * i)
    merkleLo = mMid = 0
    for j, ((lo, hi, q), (lb, lw, mb, mw)) in enumerate(zip(sig.merkle, MERKLE_LAYOUT)):
        assert lo >> 64 == 0 and hi >> 61 == 0 and 0 <= q < 5, j
        v125 = lo | hi << 64
        if j in CARRIED:
            P = CARRIED[j]
            assert v125 & ((1 << P) - 1) == 0, ("carry not cleared", j)
            merkleLo |= _bits(v125, P, 96) << lb
            mMid |= _bits(v125, P + 96, 29 - P) << mb
        else:
            merkleLo |= _bits(v125, 0, 112) << lb
            mMid |= _bits(v125, 112, 13) << mb
    allMid = cMid | mMid << 816
    midLo, remMid = _bits(allMid, 0, 1368), _bits(allMid, 1368, 7)
    c0, c1, c2, c3 = sig.ctr
    top = remMid | sig.salt << 7 | c0 << 136 | c1 << 159 | (c2 & ((1 << 20) - 1)) << 183 | c3 << 203
    quints = [n[2] for n in sig.chain] + [n[2] for n in sig.merkle] + [(c2 >> 20) % 5]
    pack5 = sum(q * 5 ** k for k, q in enumerate(quints))
    tail = pack5 + 5 ** N_QUINTS * top
    R = chainLo | merkleLo << MERKLE_BITS | midLo << MID_BITS | tail << TAIL_BITS
    return R.to_bytes(S, "little")


def flip(raw, bit):
    b = bytearray(raw)
    b[bit >> 3] ^= 1 << (bit & 7)
    return bytes(b)


def set_tail(raw, tail):
    """The signature with its 640-bit tail (bytes 2,791..2,870) replaced by `tail`."""
    R = int.from_bytes(raw, "little") & ((1 << TAIL_BITS) - 1)
    return (R | tail << TAIL_BITS).to_bytes(S, "little")


def region_of_bit(bit):
    if bit < MERKLE_BITS: return "chainLo"
    if bit < MID_BITS: return "merkleLo"
    if bit < TAIL_BITS: return "midLo"
    return "tail"


# ---------------------------------------------------------------- digest decoder (DigitsCarry.lean)

def merkle_words(ans):
    w = [int.from_bytes(ans[8 * i:8 * i + 8], "little") for i in range(4)]
    q = (w[2] % 5 + w[3] % 5) % 5
    return w[0], (w[1] & ((1 << 61) - 1)) + q * (1 << 61)


def carry_digits(l, lo, hi):
    """The L - 1 explicit digits (carryDigit)."""
    p = LAYERS[l]
    a, b = lo % p["limLo"], hi % p["limHiC"]
    return [(a // p["w"] ** c) % p["w"] for c in range(p["lLo"])] + \
           [(b // p["w"] ** c) % p["w"] for c in range(p["lHiC"])]


def extract_digits(l, lo, hi):
    """extractDigitC for c = 0..L-1: the last digit is S - prefix with Lean's truncated subtraction."""
    d = carry_digits(l, lo, hi)
    return d + [max(0, LAYERS[l]["S"] - sum(d))]


def payload(l, lo, hi):
    p = LAYERS[l]
    return lo // p["limLo"] + p["R"] * (hi // p["limHiC"])


def wots_valid(l, lo, hi):
    p = LAYERS[l]
    pre = sum(carry_digits(l, lo, hi))
    return lo // p["limLo"] < p["R"] and hi // p["limHiC"] < p["Q1"] and pre <= p["S"] and p["S"] - pre < p["w"]


def wots_accept(l, lo, hi, t):
    return wots_valid(l, lo, hi) and payload(l, lo, hi) == t


def carry_target(l, node):
    return node[0] % (1 << LAYERS[l]["P"])


def carry_clear(l, node):
    return (node[0] & ~((1 << LAYERS[l]["P"]) - 1) & M64, node[1], node[2])


def carry_splice(l, node, t):
    return (node[0] | (t % (1 << LAYERS[l]["P"])), node[1], node[2])


# ---------------------------------------------------------------- requests (Requests.lean), SHA-256 standing in for H

def words_bytes(ws):
    return b"".join((w & M64).to_bytes(8, "little") for w in ws)


def req_hmsg(salt, msg):
    top1, lo, hi = salt >> 128, salt & M64, (salt >> 64) & M64
    return words_bytes([3 + 256 * top1, 0, lo, hi]) + msg


def ht_lf_ta(pos, l):
    p = LAYERS[l]
    return (pos >> p["shift"]) % (1 << p["h"]), pos >> (p["shift"] + p["h"])


def req_wots_digest(l, lf, ctr, ta, child_root):
    return words_bytes([36 + 256 * l + 4096 * lf + (1 << 24) * (ctr % (1 << 24)), ta]) + child_root + bytes(16)


def H(b):
    return hashlib.sha256(b).digest()


# ---------------------------------------------------------------- reference verifier (Spec.lean verifyStructF), BGS root given

BGS_LIM2, BGS_LIM3 = 18444899801960547218, 18446742943946542568       # BgsCode.lean bgs_lim2_eq / bgs_lim3_eq
VERIFY_COMPS = 2349                                                     # Spec.lean
LAYER_BLOCKS = [1 + p["verify_chains"] + 6 + p["h"] for p in LAYERS]   # digest, chains, compress, climb
BGS_BLOCKS = VERIFY_COMPS - 1 - sum(LAYER_BLOCKS)                       # 454: bgsVerifyF has no early exit


def hmsg_accept(ans):
    w = [int.from_bytes(ans[8 * i:8 * i + 8], "little") for i in range(4)]
    return (w[0] >> 37) < 1390 and w[2] < BGS_LIM2 and w[3] < BGS_LIM3


def lo_node_c(ans):
    w = [int.from_bytes(ans[8 * i:8 * i + 8], "little") for i in range(4)]
    return (w[0], w[1] & ((1 << 62) - 1), (w[2] % 5 + w[3] % 5) % 5)


def lo_node_m(ans):
    n = lo_node_c(ans)
    return (n[0], n[1] & ((1 << 61) - 1), n[2])


def pack_node_m(n):
    return n[0], n[1] | n[2] << 61


def req_wots_step(l, lf, ch, st, ta, node):
    return words_bytes([24 + 256 * l + 4096 * lf + (ch << 24) + ((st % 256) << 32), ta, node[0], node[1], 0, 0, node[2], 0])


def req_wots_compress(l, lf, ta, ends):
    ws = [0] * 48
    ws[0] = 28 + 256 * l + 4096 * lf + (1 << 24) * (ta % (1 << 40))
    for c, (lo, hi, q) in enumerate(ends):
        ws[1 + 2 * c], ws[2 + 2 * c] = lo, hi | (q % 4) << 62
    ws[47] = sum((q // 4) << c for c, (_, _, q) in enumerate(ends))
    return words_bytes(ws)


def req_xmss_node(l, ht, p, ta, left, right):
    a, b = pack_node_m(left), pack_node_m(right)
    return words_bytes([32 + 256 * l + 4096 * (ht % 16) + 65536 * (p % 4096), ta, a[0], a[1], b[0], b[1], 0, 0])


def ref_verify(pk, msg, raw, rbgs):
    """verifyStructF with the BGS root `rbgs` (32 bytes, the machine's) taken as given. Returns
    (accept, blocks, reason, [the four layer digest requests made, in order])."""
    s = decode(raw)
    if not s.valid:
        return False, 0, "tail out of range", []
    hm = H(req_hmsg(s.salt, msg))
    if not hmsg_accept(hm):
        return False, 1, "message gate", []
    pos = int.from_bytes(hm[:8], "little") % (1 << 37)
    blocks, child, reqs = 1 + BGS_BLOCKS, rbgs, []
    for l, p in enumerate(LAYERS):
        lf, ta = ht_lf_ta(pos, l)
        auth = [s.merkle[p["mbase"] + k] for k in range(p["h"])]
        if carry_target(l, auth[0]) != 0:
            return False, blocks, f"layer {l} carry not cleared", reqs
        rq = req_wots_digest(l, lf, s.ctr[l], ta, child)
        reqs.append(rq)
        blocks += 1
        lo, hi = merkle_words(H(rq))
        if not wots_valid(l, lo, hi):
            return False, blocks, f"layer {l} digest", reqs
        auth[0] = carry_splice(l, auth[0], payload(l, lo, hi))
        digs = extract_digits(l, lo, hi)
        ends = []
        for c in range(p["L"]):
            node = s.chain[p["cbase"] + c]
            for st in range(digs[c], p["w"] - 1):
                node = lo_node_c(H(req_wots_step(l, lf, c, st, ta, node)))
                blocks += 1
            ends.append(node)
        cur = lo_node_m(H(req_wots_compress(l, lf, ta, ends)))
        blocks += 6
        for k in range(p["h"]):
            idx = lf >> k
            left, right = (cur, auth[k]) if idx % 2 == 0 else (auth[k], cur)
            ans = H(req_xmss_node(l, k + 1, idx // 2, ta, left, right))
            blocks += 1
            cur, child = lo_node_m(ans), ans
    lo, hi = pack_node_m(cur)
    ok = pk == lo.to_bytes(8, "little") + hi.to_bytes(8, "little")
    return ok, blocks, "accepted" if ok else "public key", reqs


# ---------------------------------------------------------------- self-tests

def _rand_sig(rng, extreme=None):
    def nodeC():
        return (rng.getrandbits(64), rng.getrandbits(62), rng.randrange(5))
    def nodeM():
        return (rng.getrandbits(64), rng.getrandbits(61), rng.randrange(5))
    chain = [nodeC() for _ in range(N_CHAIN)]
    merkle = [nodeM() for _ in range(N_MERKLE)]
    for j, P in CARRIED.items():
        l = [5, 15, 25, 34].index(j)
        merkle[j] = carry_clear(l, merkle[j])
    ctr = [rng.randrange(p["cap"]) for p in LAYERS]
    salt = rng.getrandbits(129)
    if extreme == "max":
        chain = [((1 << 64) - 1, (1 << 62) - 1, 4)] * N_CHAIN
        merkle = [((1 << 64) - 1, (1 << 61) - 1, 4)] * N_MERKLE
        for j in CARRIED:
            merkle[j] = carry_clear([5, 15, 25, 34].index(j), merkle[j])
        ctr, salt = [p["cap"] - 1 for p in LAYERS], (1 << 129) - 1
    if extreme == "zero":
        chain, merkle = [(0, 0, 0)] * N_CHAIN, [(0, 0, 0)] * N_MERKLE
        ctr, salt = [0, 0, 0, 0], 0
    return Sig(chain, merkle, salt, ctr)


def _same(a, b):
    return (a.chain, a.merkle, a.salt, a.ctr, a.valid) == (b.chain, b.merkle, b.salt, b.ctr, b.valid)


def self_test(data_path=None):
    rng = random.Random(2871)
    # sizes and limits (Spec.lean)
    assert CHAIN_LO_BYTES + MERKLE_LO_BYTES + MID_BYTES + TAIL_BYTES == S
    assert TAIL_LIMIT < 1 << 640 and 5 ** 179 < 1 << 416
    assert [p["verify_chains"] for p in LAYERS] == [386, 408, 483, 552]
    assert [p["L"] for p in LAYERS] == [23, 22, 21, 20]
    for l, p in enumerate(LAYERS):
        assert p["R"] * p["Q1"] == 1 << p["P"] and p["limLo"] * p["R"] <= 1 << 64
        assert p["limHiC"] * p["Q1"] <= 5 << 61 and p["N"] == 1 << p["h"]
        assert p["cap"] <= 1 << p["cbits"]
    assert sum(p["P"] for p in LAYERS) == 51
    assert [chain_field(i) for i in (0, 19, 20, 45, 49, 71, 72, 115, 134, 135)] == [
        "bgs0[0]", "bgsHi[3][3]", "bgs5.guard", "bgsL.guard", "ht[0].wots[0]", "ht[0].wots[22]", "ht[1].wots[0]",
        "ht[3].wots[0]", "ht[3].wots[19]", "uPath0"]
    assert [merkle_field(j) for j in (0, 4, 5, 14, 15, 25, 34, 41)] == [
        "uPath[0]", "uPath[4]", "ht[0].auth[0]", "ht[0].auth[9]", "ht[1].auth[0]", "ht[2].auth[0]", "ht[3].auth[0]",
        "ht[3].auth[7]"]
    # the image's layer rows agree with the Lean parameters
    if data_path:
        d = open(data_path, "rb").read()
        q = [int.from_bytes(d[i:i + 8], "little") for i in range(0, 512, 8)]
        for l, p in enumerate(LAYERS):
            row = q[16 * l:16 * l + 16]
            want = [p["h"], p["N"], p["L"], p["w"], p["lLo"], p["lHiC"], p["limLo"], p["limHiC"], p["R"], p["Q1"],
                    p["S"], p["P"], p["shift"], p["cap"], p["cbase"], N_CHAIN + p["mbase"]]
            assert row == want, (l, row, want)
    # round trips: encode . decode on random, all-max and all-zero structures; decode . encode on random bytes
    n = 0
    for k in range(300):
        s = _rand_sig(rng, "max" if k == 0 else "zero" if k == 1 else None)
        raw = encode(s)
        t = decode(raw)
        assert t.valid and _same(s, t), k
        assert encode(t) == raw
        n += 1
    for k in range(300):
        raw = rng.getrandbits(8 * S).to_bytes(S, "little")
        if k < 3:
            raw = set_tail(raw, [TAIL_LIMIT - 1, 0, rng.randrange(TAIL_LIMIT)][k])
        t = decode(raw)
        if t.valid:
            assert encode(t) == raw, k
            n += 1
        else:
            assert int.from_bytes(raw, "little") >> TAIL_BITS >= TAIL_LIMIT
    for tail in (TAIL_LIMIT, TAIL_LIMIT + 1, (1 << 640) - 1):
        assert not decode(set_tail(bytes(S), tail)).valid
    # every wire bit belongs to exactly one field: flipping it changes the decoded structure or makes it invalid
    base = encode(_rand_sig(rng))
    sb = decode(base)
    for bit in list(range(0, 8 * S, 7)) + list(range(TAIL_BITS, 8 * S)):
        t = decode(flip(base, bit))
        assert not t.valid or not _same(sb, t), bit
    # digest decoder: the digits rebuild lo and hi; a target is reached by construction
    for l, p in enumerate(LAYERS):
        for _ in range(2000):
            t = rng.randrange(1 << p["P"])
            q0, q1 = t % p["R"], t // p["R"]
            digs = [rng.randrange(p["w"]) for _ in range(p["L"] - 1)]
            lo = sum(x * p["w"] ** c for c, x in enumerate(digs[:p["lLo"]])) + p["limLo"] * q0
            hi = sum(x * p["w"] ** c for c, x in enumerate(digs[p["lLo"]:])) + p["limHiC"] * q1
            assert lo < 1 << 64 and hi < 5 << 61
            assert carry_digits(l, lo, hi) == digs and payload(l, lo, hi) == t
            ok = 0 <= p["S"] - sum(digs) < p["w"]
            assert wots_valid(l, lo, hi) == ok and wots_accept(l, lo, hi, t) == ok
            if ok:
                assert sum(extract_digits(l, lo, hi)) == p["S"]
            assert not wots_accept(l, lo, hi, (t + 1) % (1 << p["P"]))
        node = (rng.getrandbits(64), rng.getrandbits(61), 3)
        c = carry_clear(l, node)
        assert carry_target(l, c) == 0 and carry_splice(l, c, carry_target(l, node)) == node
    return n


# ---------------------------------------------------------------- the reference against the interpreter's RAM

REG = {n: i for i, n in enumerate(["zero", "ra", "sp", "gp", "tp", "t0", "t1", "t2", "s0", "s1", "a0", "a1", "a2",
                                     "a3", "a4", "a5", "a6", "a7", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9",
                                     "s10", "s11", "t3", "t4", "t5", "t6"])}
HBUF, HOUT, CLAIM, POS, WOTS_DIG, AUTH0 = 0x1000, 0x1040, 0x1080, 0x1100, 0x1500, 0x1A00

# (program, label, words after it, expected instruction text, what is read there)
SNAPS = {
    "v_req":    ("verify", "ht_verify", 61, "ecall", (HBUF, 64)),               # the layer digest request
    "v_dec":    ("verify", "ht_verify", 66, "beq a0, zero, +576", (WOTS_DIG, 184)),   # wots_eval_digest returned
    "v_chain":  ("verify", "ht_verify", 112, "jal ra, -3904", (0, 0)),           # run_chain_c of chain s5
    "v_splice": ("verify", "hv_no_splice", 0, "srl t5, s2, s5", (0, 0)),        # after the splice (s5 = 0)
    "v_root":   ("verify", "hv_xmss_done", 0, "addi t0, zero, 3", (HOUT, 32)),  # the layer root
    "s_ok":     ("sign", "hs_grind_ok", 0, "slli t0, s0, 3", (HBUF, 0x60)),     # counter found: HBUF, HOUT
    "s_dig":    ("sign", "hs_grind_ok", 0, "slli t0, s0, 3", (WOTS_DIG, 184)),
    "s_auth0":  ("sign", "hs_grind_ok", 0, "slli t0, s0, 3", (AUTH0, 24)),
    "s_clear":  ("sign", "hs_auth_store", 0, "sd t3, 0(t1)", (0, 0)),           # the auth node written to NARR
}


def _snap_pc(lab, prog, label, off, text):
    import rv
    pc = lab["labels"][prog][label] + 4 * off
    code = (Path(__file__).resolve().parent / f"images/f5_{prog}.code").read_bytes()
    w = int.from_bytes(code[pc - 0x1000:pc - 0x1000 + 4], "little")
    assert rv.text(w, pc) == text, (label, off, rv.text(w, pc), text)
    return pc


def _read_snaps(path):
    out = []
    for line in Path(path).read_text().splitlines():
        p = line.split(" ")
        regs = [0] + [int(x, 16) for x in p[2:33]]
        out.append((int(p[1]), regs, bytes.fromhex(p[33]) if len(p) > 33 else b""))
    return out


def _u64(b, i):
    return int.from_bytes(b[8 * i:8 * i + 8], "little")


def ram_checks(work):
    """On the D3 signatures (work/cache.json): run the verifier and the signer with --snap at the points of SNAPS and
    hold the RAM and registers there to this reference. Returns a dict of counts; raises AssertionError."""
    import json, subprocess
    here = Path(__file__).resolve().parent
    lab = json.loads((here / "images/labels.json").read_text())
    cache = json.loads((Path(work) / "cache.json").read_text())
    exe = Path(work) / "f5run"
    pcs = {k: _snap_pc(lab, *v[:4]) for k, v in SNAPS.items()}
    cnt = dict(signatures=0, layers=0, digits=0, chains=0, splices=0, counters_searched=0, clears=0)
    for r in cache["runs"]:
        sk, pk, msg, sig = (bytes.fromhex(r[x]) for x in ("sk", "pk", "msg", "sig"))
        s = decode(sig)
        hm = H(req_hmsg(s.salt, msg))
        pos = _u64(hm, 0) & ((1 << 37) - 1)
        # verifier
        (Path(work) / "vin").write_bytes(pk + msg + sig)
        args, files = [], {}
        for k, (prog, *_, (a, n)) in SNAPS.items():
            if prog == "verify":
                files[k] = Path(work) / f"snap_{k}"
                args += ["--snap", pcs[k], a, n, files[k]]
        subprocess.run([str(exe), "verify", str(here / "images/f5_verify.code"), str(here / "images/f5_verify.data"),
                        str(Path(work) / "vin"), *map(str, args)], check=True, capture_output=True)
        req, dec, chs, spl, roots = (_read_snaps(files[k]) for k in ("v_req", "v_dec", "v_chain", "v_splice", "v_root"))
        assert len(spl) == sum(p["h"] for p in LAYERS)          # every climb step; the splice is at s5 = 0
        spl = [x for x in spl if x[1][REG["s5"]] == 0]
        assert len(req) == len(dec) == len(roots) == 4 and len(spl) == 4, (len(req), len(dec), len(spl))
        assert len(chs) == sum(p["L"] for p in LAYERS)
        child = None
        ci = 0
        for l, p in enumerate(LAYERS):
            lf, ta = ht_lf_ta(pos, l)
            hb = req[l][2]
            assert req[l][1][REG["s0"]] == l
            if child is not None:
                assert hb[16:48] == child, ("child root of layer", l)
            assert hb == req_wots_digest(l, lf, s.ctr[l], ta, hb[16:48]), ("digest request", l)
            ans = H(hb)
            lo, hi = merkle_words(ans)
            ok, t = wots_valid(l, lo, hi), payload(l, lo, hi)
            regs, ram = dec[l][1], dec[l][2]
            assert ok and regs[REG["a0"]] == 1 and regs[REG["a1"]] == t, ("decoder verdict / payload", l)
            digs = extract_digits(l, lo, hi)
            assert [_u64(ram, c) for c in range(p["L"])] == digs, ("digits", l)
            cnt["digits"] += p["L"]
            for c in range(p["L"]):
                cr = chs[ci][1]; ci += 1
                node = s.chain[p["cbase"] + c]
                assert (cr[REG["a0"]], cr[REG["a1"]], cr[REG["a2"]]) == node, ("chain node", l, c)
                assert cr[REG["a6"]] == digs[c] and cr[REG["a7"]] == p["w"] - 1 - digs[c], ("chain steps", l, c)
                assert cr[REG["a3"]] == 24 + 256 * l + 4096 * lf + (c << 24) and cr[REG["a4"]] == ta
                cnt["chains"] += 1
            sr = spl[l][1]
            assert sr[REG["s5"]] == 0 and sr[REG["s0"]] == l
            want = carry_splice(l, s.merkle[p["mbase"]], t)
            assert (sr[REG["t2"]], sr[REG["t3"]], sr[REG["t4"]]) == want, ("splice", l)
            assert carry_target(l, s.merkle[p["mbase"]]) == 0
            cnt["splices"] += 1
            child = roots[l][2]
            cnt["layers"] += 1
        # signer
        (Path(work) / "skmsg").write_bytes(sk + msg)
        args, files = [], {}
        for k, (prog, *_, (a, n)) in SNAPS.items():
            if prog == "sign":
                files[k] = Path(work) / f"snap_{k}"
                args += ["--snap", pcs[k], a, n, files[k]]
        subprocess.run([str(exe), "sign", str(here / "images/f5_sign.code"), str(here / "images/f5_sign.data"),
                        str(Path(work) / "skmsg"), *map(str, args)], check=True, capture_output=True)
        ok_, dg, a0s, clr = (_read_snaps(files[k]) for k in ("s_ok", "s_dig", "s_auth0", "s_clear"))
        assert len(ok_) == 4 and len(clr) == sum(p["h"] for p in LAYERS)
        clr0 = [x for x in clr if x[1][REG["s9"]] == 0]
        assert len(clr0) == 4
        for l, p in enumerate(LAYERS):
            regs, ram = ok_[l][1], ok_[l][2]
            hb, ans = ram[:64], ram[64:96]
            lf, ta = ht_lf_ta(pos, l)
            auth0 = (_u64(a0s[l][2], 0), _u64(a0s[l][2], 1), _u64(a0s[l][2], 2))
            target = carry_target(l, auth0)
            assert regs[REG["s0"]] == l and regs[REG["s6"]] == target, ("target", l)
            ctr = regs[REG["s4"]]
            assert ctr == s.ctr[l], ("counter in the signature", l)
            assert hb == req_wots_digest(l, lf, ctr, ta, hb[16:48]) and H(hb) == ans, ("search request", l)
            lo, hi = merkle_words(ans)
            assert wots_accept(l, lo, hi, target)
            assert [_u64(dg[l][2], c) for c in range(p["L"])] == extract_digits(l, lo, hi)
            for c in range(ctr):                      # the first accepting counter: no smaller one accepts
                lo2, hi2 = merkle_words(H(req_wots_digest(l, lf, c, ta, hb[16:48])))
                assert not wots_accept(l, lo2, hi2, target), ("an earlier counter accepts", l, c)
            cnt["counters_searched"] += ctr + 1
            cr = clr0[l][1]
            assert cr[REG["s0"]] == l and cr[REG["t3"]] == carry_clear(l, auth0)[0], ("cleared auth[l][0]", l)
            assert s.merkle[p["mbase"]] == carry_clear(l, auth0), ("signature's auth[l][0]", l)
            cnt["clears"] += 1
        cnt["signatures"] += 1
    return cnt


if __name__ == "__main__":
    import sys
    here = Path(__file__).resolve().parent
    n = self_test(here / "images/f5_verify.data")
    print(f"{n} round trips; layer rows of the image's data match the Lean parameters")
    work = Path(sys.argv[sys.argv.index("--work") + 1]) if "--work" in sys.argv else \
        Path("./work/f5-asm")
    if (work / "cache.json").exists() and (work / "f5run").exists():
        import json
        for r in json.loads((work / "cache.json").read_text())["runs"]:      # the D3 signatures round-trip
            raw = bytes.fromhex(r["sig"])
            assert decode(raw).valid and encode(decode(raw)) == raw
        c = ram_checks(work)
        print("RAM checks on the D3 signatures: " + ", ".join(f"{v} {k}" for k, v in c.items()))
    else:
        print("no D3 cache in the work directory: run test_f5.py first for the RAM checks")
    print("F5FORMAT SELF-TESTS PASSED")
