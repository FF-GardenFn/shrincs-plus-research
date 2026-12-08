"""E1: reference of the 2,870-byte wire (f5/SPEC.md section 4) and of the verifier with the dense decoder.

Wire, the signature read as one little-endian integer of 2,870 bytes:
  chainLo  bytes    0..2039: 136 x 120 bits (unchanged);
  merkleLo bytes 2040..2619: 38 x 112 uncarried + the four carried slots 5, 15, 25, 34 sending the 96 bits just above
           their omitted low P = 15, 16, 15, 14 bits (same order and widths of the regions as before);
  midLo    bytes 2620..2789: the low 1,360 of the 1,366 middle bits (136 x 6 chain, then the Merkle mids: 13 per
           uncarried slot, 29 - P = 14, 13, 14, 15 for the carried ones);
  tail     bytes 2790..2869: pack5(179 quints) + 5^179 top, top (223 bits, low first) = remMid 6 | salt 129 | ctr0 23
           | ctr1 24 | ctr2Lo 20 | ctr3 21; quint 178 = ctr2 >> 20; valid iff tail < 5^179 2^223.
Everything else (the nodes, the requests, the chains, the climb) is the leader's (f5format.py).

    python3 -B f5dformat.py      self-tests; last line F5DFORMAT SELF-TESTS PASSED
"""
import random

import dense_ref as D
import f5format as F

S = 2870
N_CHAIN, N_MERKLE, N_NODES, N_QUINTS = 136, 42, 178, 179
TOP_BITS = 223
REM_MID_BITS = 6
MID_BITS_ALL = 1366
TAIL_LIMIT = 5 ** N_QUINTS << TOP_BITS
CHAIN_BITS, MERKLE_BITS, MID_BITS, TAIL_BITS = 0, 16320, 20960, 22320
CARRIED = {5: 15, 15: 16, 25: 15, 34: 14}
CARRIED_SLOTS = [5, 15, 25, 34]
M64 = (1 << 64) - 1
LAYERS = F.LAYERS           # h, L, w, shift, cbase, mbase, cap, cbits: unchanged
DP = D.DENSE_P


def _merkle_layout():
    out, lo, mid = [], 0, 0
    for j in range(N_MERKLE):
        if j in CARRIED:
            P = CARRIED[j]
            out.append((lo, 96, mid, 29 - P)); lo += 96; mid += 29 - P
        else:
            out.append((lo, 112, mid, 13)); lo += 112; mid += 13
    assert (lo, mid) == (4640, 550), (lo, mid)
    return out


MERKLE_LAYOUT = _merkle_layout()
_bits = F._bits
Sig = F.Sig


def decode(raw):
    assert len(raw) == S
    R = int.from_bytes(raw, "little")
    chainLo, merkleLo = _bits(R, CHAIN_BITS, 16320), _bits(R, MERKLE_BITS, 4640)
    midLo, tail = _bits(R, MID_BITS, 1360), _bits(R, TAIL_BITS, 640)
    valid = tail < TAIL_LIMIT
    qNat, topNat = tail % 5 ** N_QUINTS, tail // 5 ** N_QUINTS
    top = topNat & ((1 << TOP_BITS) - 1)
    remMid, salt = _bits(top, 0, 6), _bits(top, 6, 129)
    c0, c1, c2lo, c3 = _bits(top, 135, 23), _bits(top, 158, 24), _bits(top, 182, 20), _bits(top, 202, 21)
    c2 = (c2lo + (((qNat // 5 ** N_NODES) % 5) << 20)) & ((1 << 23) - 1)
    allMid = midLo | (remMid << 1360)
    cMid, mMid = _bits(allMid, 0, 816), _bits(allMid, 816, 550)
    quint = lambda k: (qNat // 5 ** k) % 5
    chain = []
    for i in range(N_CHAIN):
        lo120, mid6 = _bits(chainLo, 120 * i, 120), _bits(cMid, 6 * i, 6)
        chain.append((lo120 & M64, (mid6 << 56) | (lo120 >> 64), quint(i)))
    merkle = []
    for j, (lb, lw, mb, mw) in enumerate(MERKLE_LAYOUT):
        q = quint(N_CHAIN + j)
        if j in CARRIED:
            v125 = ((_bits(mMid, mb, mw) << 96 | _bits(merkleLo, lb, 96)) << CARRIED[j]) & ((1 << 125) - 1)
            merkle.append((v125 & M64, v125 >> 64, q))
        else:
            lo112, mid13 = _bits(merkleLo, lb, 112), _bits(mMid, mb, 13)
            merkle.append((lo112 & M64, (mid13 << 48) | (lo112 >> 64), q))
    return Sig(chain, merkle, salt, [c0, c1, c2, c3], valid, extra=dict(tail=tail, remMid=remMid))


def encode(sig):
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
    midLo, remMid = _bits(allMid, 0, 1360), _bits(allMid, 1360, 6)
    c0, c1, c2, c3 = sig.ctr
    top = remMid | sig.salt << 6 | c0 << 135 | c1 << 158 | (c2 & ((1 << 20) - 1)) << 182 | c3 << 202
    assert top < 1 << TOP_BITS
    quints = [n[2] for n in sig.chain] + [n[2] for n in sig.merkle] + [(c2 >> 20) % 5]
    tail = sum(q * 5 ** k for k, q in enumerate(quints)) + 5 ** N_QUINTS * top
    R = chainLo | merkleLo << MERKLE_BITS | midLo << MID_BITS | tail << TAIL_BITS
    return R.to_bytes(S, "little")


def set_tail(raw, tail):
    R = int.from_bytes(raw, "little") & ((1 << TAIL_BITS) - 1)
    return (R | tail << TAIL_BITS).to_bytes(S, "little")


def carry_target(l, node):
    return node[0] % (1 << DP[l])


def carry_clear(l, node):
    return (node[0] & ~((1 << DP[l]) - 1) & M64, node[1], node[2])


def carry_splice(l, node, t):
    return (node[0] | (t % (1 << DP[l])), node[1], node[2])


def ref_verify(pk, msg, raw, rbgs, force=None):
    """The verifier with the dense decoder; the BGS root rbgs (32 bytes) is taken as given (from the machine).
    force = {layer: (lo, hi)} replaces that layer's merkleWords (the tests' answer hook; the request stays).
    Returns (accept, blocks, reason, [layer digest requests in order])."""
    s = decode(raw)
    if not s.valid:
        return False, 0, "tail out of range", []
    hm = F.H(F.req_hmsg(s.salt, msg))
    if not F.hmsg_accept(hm):
        return False, 1, "message gate", []
    pos = int.from_bytes(hm[:8], "little") % (1 << 37)
    blocks, child, reqs = 1 + F.BGS_BLOCKS, rbgs, []
    cur = None
    for l, p in enumerate(LAYERS):
        lf, ta = F.ht_lf_ta(pos, l)
        auth = [s.merkle[p["mbase"] + k] for k in range(p["h"])]
        if carry_target(l, auth[0]) != 0:
            return False, blocks, f"layer {l} carry not cleared", reqs
        rq = F.req_wots_digest(l, lf, s.ctr[l], ta, child)
        reqs.append(rq)
        blocks += 1
        lo, hi = F.merkle_words(F.H(rq))
        if force and l in force:
            lo, hi = force[l]
        ok, t, digs = D.decode(l, lo, hi)
        if not ok:
            return False, blocks, f"layer {l} digest", reqs
        auth[0] = carry_splice(l, auth[0], t)
        ends = []
        for c in range(p["L"]):
            node = s.chain[p["cbase"] + c]
            for st in range(digs[c], p["w"] - 1):
                node = F.lo_node_c(F.H(F.req_wots_step(l, lf, c, st, ta, node)))
                blocks += 1
            ends.append(node)
        cur = F.lo_node_m(F.H(F.req_wots_compress(l, lf, ta, ends)))
        blocks += 6
        for k in range(p["h"]):
            idx = lf >> k
            left, right = (cur, auth[k]) if idx % 2 == 0 else (auth[k], cur)
            ans = F.H(F.req_xmss_node(l, k + 1, idx // 2, ta, left, right))
            blocks += 1
            cur, child = F.lo_node_m(ans), ans
    lo, hi = F.pack_node_m(cur)
    ok = pk == lo.to_bytes(8, "little") + hi.to_bytes(8, "little")
    return ok, blocks, "accepted" if ok else "public key", reqs


def _rand_sig(rng, extreme=None):
    nodeC = lambda: (rng.getrandbits(64), rng.getrandbits(62), rng.randrange(5))
    nodeM = lambda: (rng.getrandbits(64), rng.getrandbits(61), rng.randrange(5))
    chain = [nodeC() for _ in range(N_CHAIN)]
    merkle = [nodeM() for _ in range(N_MERKLE)]
    ctr = [rng.randrange(p["cap"]) for p in LAYERS]
    salt = rng.getrandbits(129)
    if extreme == "max":
        chain = [(M64, (1 << 62) - 1, 4)] * N_CHAIN
        merkle = [(M64, (1 << 61) - 1, 4)] * N_MERKLE
        ctr, salt = [p["cap"] - 1 for p in LAYERS], (1 << 129) - 1
    if extreme == "zero":
        chain, merkle, ctr, salt = [(0, 0, 0)] * N_CHAIN, [(0, 0, 0)] * N_MERKLE, [0, 0, 0, 0], 0
    for l, j in enumerate(CARRIED_SLOTS):
        merkle[j] = carry_clear(l, merkle[j])
    return Sig(chain, merkle, salt, ctr)


def _same(a, b):
    return (a.chain, a.merkle, a.salt, a.ctr, a.valid) == (b.chain, b.merkle, b.salt, b.ctr, b.valid)


def self_test():
    rng = random.Random(2870)
    assert 2040 + 580 + 170 + 80 == S and MID_BITS + 1360 == TAIL_BITS and TAIL_BITS + 640 == 8 * S
    assert 816 + 550 == MID_BITS_ALL and MID_BITS_ALL - 1360 == REM_MID_BITS
    assert [29 - CARRIED[j] for j in CARRIED_SLOTS] == [14, 13, 14, 15]
    assert [MERKLE_LAYOUT[j][2] for j in CARRIED_SLOTS] == [65, 196, 326, 444]       # Merkle-middle offsets (study)
    assert TAIL_LIMIT < 1 << 639 < 5 ** 179 << 224
    n = 0
    for k in range(300):
        s = _rand_sig(rng, "max" if k == 0 else "zero" if k == 1 else None)
        raw = encode(s)
        t = decode(raw)
        assert t.valid and _same(s, t), k
        assert encode(t) == raw
        n += 1
    for k in range(300):                        # decode . encode on random bytes whose tail is in range
        raw = rng.getrandbits(8 * S).to_bytes(S, "little")
        if k % 2:
            raw = set_tail(raw, rng.randrange(TAIL_LIMIT))
        t = decode(raw)
        if t.valid:
            assert encode(t) == raw, k
            n += 1
    # the two integers either side of the cutoff, and other illegal tails
    zero = encode(_rand_sig(rng, "zero"))
    assert decode(set_tail(zero, TAIL_LIMIT - 1)).valid and encode(decode(set_tail(zero, TAIL_LIMIT - 1))) == \
        set_tail(zero, TAIL_LIMIT - 1)
    for tail in (TAIL_LIMIT, TAIL_LIMIT + 1, 5 ** 179 << 224, (1 << 640) - 1, 1 << 639):
        assert not decode(set_tail(zero, tail)).valid, tail
    # every wire bit belongs to one field: a flip changes the structure or makes the tail illegal
    base = encode(_rand_sig(rng))
    sb = decode(base)
    for bit in list(range(0, 8 * S, 7)) + list(range(TAIL_BITS, 8 * S)):
        t = decode(F.flip(base, bit))
        assert not t.valid or not _same(sb, t), bit
    # the old wire is not accepted as the new: 2,871 != 2,870 bytes (by construction), and the top shrank by one bit
    return n


if __name__ == "__main__":
    n = self_test()
    print(f"{n} round trips; cutoff 5^179 * 2^223: tail - 1 accepted and canonical, tail rejected")
    print("F5DFORMAT SELF-TESTS PASSED")
