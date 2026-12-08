#!/usr/bin/env python3
"""Replay the DEF lane's Scheme, WotsCode and Wide-to-compact Codec, in query order.

No project Python imports. Only deterministic codebook arithmetic is memoized: each
executed hQuery constructs a fresh frame, hashes it and charges its actual size.
Run: python3 work/replay.py
"""
from __future__ import annotations

import ast
import hashlib
import json
import re
import struct
from dataclasses import dataclass
from functools import cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PARAMS = (ROOT / "leader-2825/submission/ShrincsGolfCandidate/M167_2832/Params.lean").read_text()


def nat(name):
    return int(re.search(rf"^abbrev {name}\s*: Nat := (\d+)\s*$", PARAMS, re.M)[1])


def layer_table(name):
    body = re.search(rf"^def {name} : Nat → Nat\s*\n((?:  \|.*\n)+)", PARAMS, re.M)[1]
    cases = dict(re.findall(r"\| (\d+|_) => (\w+)", body))
    vals = [cases.get(str(i), cases["_"]) for i in range(4)]
    return tuple(int(v) if v.isdigit() else nat(v) for v in vals)


H, OFF, N, W, L, V, T, CAP, RANKS, AUTH_HI = map(layer_table, (
    "htHeight", "htBitOffset", "htN", "htW", "htL", "htV", "htCarryT", "htMaxCtr", "N_HTX", "htAuth0HiRadix"))
SEARCHED = tuple(ast.literal_eval(re.search(r"^def searchedLayers .* := (\[.*\])$", PARAMS, re.M)[1]))
TRIALS, HIT, TMSG, TOP_HI, WIDE = map(nat, ("PAD_TRIALS", "K_HIT_144", "HMSG_T_MSG", "AUTH_TOP_HI_RADIX", "WIDE_BYTES"))
M = 136 << 120
MASK64, MASK96, MASK104, MASK120, MASK128 = ((1 << k) - 1 for k in (64, 96, 104, 120, 128))
RADICES = (*CAP, TOP_HI, *AUTH_HI, 64, *(146,) * 5, *(136,) * 166)


def le(x, size):
    return x.to_bytes(size, "little")


def word(a, i):
    return (a >> (64*i)) & MASK64


def red(a, width=120, radix=136):
    return a % (1 << width) + ((word(a, 2) % radix) << width)


def header(tag, kind, layer, j, k, step, high):
    return (tag % 256 + ((kind % 16) << 8) + ((layer % 16) << 12) + ((j % 4096) << 16)
            + ((k % 32) << 28) + ((step % 128) << 33) + ((high % (1 << 24)) << 40))


class Queries:
    def __init__(self, fn=lambda b: hashlib.sha256(b).digest()):
        self.fn = fn
        self.calls = self.blocks = 0

    def ask(self, frame):
        self.calls += 1
        self.blocks += len(frame) // 64
        assert len(frame) in (64, 384)
        return int.from_bytes(self.fn(frame), "little")

    def circuit(self, kind, layer, addr, j, k, step, nodes):
        high = sum((x >> 128) << i for i, x in enumerate(nodes))
        prefix = struct.pack("<QQ", header(0, kind, layer, j, k, step, high), addr)
        body = b"".join(le(x & MASK128, 16) for x in nodes)
        return self.ask((prefix + body).ljust(384 if kind == 1 else 64, b"\0"))

    def prf(self, bgs, layer, addr, j, k, seed):
        return self.ask(struct.pack("<QQ", header(1, int(bgs), layer, j, k, 0, 0), addr) + le(seed, 16) + bytes(32))

    def message(self, tag, key_or_r, msg):
        return self.ask(le(tag, 8) + le(key_or_r, 16) + le(msg, 32) + bytes(8))

    def hwots(self, l, tree, leaf, ctr, x, y):
        h = 4 + (l << 8) + (leaf << 12) + (ctr << 24) + ((x >> 128) << 48) + ((y >> 128) << 49)
        return self.ask(struct.pack("<QQ", h, tree) + le(x & MASK128, 16) + le(y & MASK128, 16) + bytes(16))

    def raw_join(self, l, tree, j, k, x, y):
        return self.circuit(2, l, tree, j, k, 0, (x, y))

    def join(self, l, tree, j, k, x, y):
        return red(self.raw_join(l, tree, j, k, x, y))


# HMsgCode: the address is the sparse concatenation of the four physical leaves.
@dataclass
class Good:
    ht: tuple
    pos: int
    owners: list
    leaves: list
    ranks: list


def decode_hmsg_carry(a):
    w0, w1, w2, w3 = (word(a, j) for j in range(4))
    v = w1 >> 10
    base, nm5 = 12493*402*171, 212**5
    q1, q2 = (1 << 54)//base, (1 << 64)//nm5
    g = (v//base)*q2 + w2//nm5
    if not (v < q1*base and w2 < q2*nm5 and w3 < q2*nm5 and g < q1*q2//TMSG*TMSG):
        return None
    v1 = v % base
    pos_hi, ranks = v1 % 12493, v1 // 12493
    ht = (32*(pos_hi % 31) + (w0 & 31), 32*(pos_hi//31 % 31) + ((w0 >> 5) & 31),
          (w0 >> 10) & 511, 32*(pos_hi//961 % 13) + ((w0 >> 19) & 31))
    pos = sum(f << off for f, off in zip(ht, OFF))
    leaves = [(w0 >> (28+4*j)) & 15 for j in range(9)] + [w1 & 15, (w1 >> 4) & 15, (w1 >> 8) & 3]
    owners = [(w0 >> 24) & 15]
    for f in leaves[:11]:
        owners.append((owners[-1] % 16)*16 + f)
    middle = [(wi % nm5)//212**j % 212 for wi in (w2, w3) for j in range(5)]
    return Good(ht, pos, owners, leaves, [ranks % 402, *middle, ranks//402 % 171]), g % TMSG


# WotsCode.dpCnt, dpAtMost, mitmFindS0, unrankExact/AtMost.
@cache
def dp_cnt(w, k, c, s):
    if k == 0:
        return int(c == 0 and s == 0)
    return sum(dp_cnt(w, k-1, c-int(d == w-2), s-d)
               for d in range(min(w-1, s)+1) if c or d != w-2)


def count_half(w, k, c, s, exact):
    return dp_cnt(w, k, c, s) + (dp_cnt(w, k, 0, s) if c and not exact else 0)


def unrank_half(w, k, c, s, rank, exact):
    digits = []
    for n in reversed(range(k)):
        for d in range(min(w-1, s)+1):
            if d == w-2 and c == 0:
                continue
            nc = c - int(d == w-2)
            cnt = count_half(w, n, nc, s-d, exact)
            if rank < cnt:
                digits.append(d)
                s, c = s-d, nc
                break
            rank -= cnt
        else:
            raise AssertionError("rank outside half")
    assert s == rank == 0
    return digits


@cache
def unrank_wots(l, rank):
    w, v, n0, n1 = W[l], V[l], L[l]//2, (L[l]+1)//2
    for s0 in range(v+1):
        for c in (0, 1):
            right = count_half(w, n1, 1-c, v-s0, False)
            size = dp_cnt(w, n0, c, s0) * right
            if rank < size:
                return (unrank_half(w, n0, c, s0, rank//right, True)
                        + unrank_half(w, n1, 1-c, v-s0, rank % right, False))
            rank -= size
    raise AssertionError("rank outside codebook")


def decode_hwots(l, a):
    x = a % (1 << 144)
    if x < HIT*T[l]*RANKS[l]:
        return x % RANKS[l], x//RANKS[l] % T[l]
    return None


# BgsCode.unrankRec, Scheme.bgsBuildOwnerM and bgsVerifyRoundM.
def bgs_shape(ri):
    if ri == 0:
        return (7, 9, 10, 10), 12
    if ri == 11:
        return (10, 16, 20), 21
    return (7, 8, 8, 4), 10


@cache
def sw(caps, rem):
    if not caps:
        return int(rem == 0)
    return sum(sw(caps[1:], rem-d) for d in range(min(caps[0], rem)+1))


def round_digits(ri, rank):
    caps, rem = bgs_shape(ri)
    out = []
    for i, limit in enumerate(caps):
        for d in range(min(limit, rem)+1):
            n = sw(caps[i+1:], rem-d)
            if rank < n:
                rem -= d
                out.append(d)
                break
            rank -= n
    assert rem == rank == 0
    return out


def guard_chain(q, ri, addr, depth, j, start, steps, x):
    for st in range(start, start+steps):
        a = q.circuit(3, ri, addr, j, depth, st, (x,))
        x = red(a, 121, 146 if (ri, depth, st) == (11, 2, 0) else 136)
    return x


def guard_save(q, ri, addr, d, j, cap, save, x):
    pre = cap if save is None else cap-save
    m = guard_chain(q, ri, addr, d, j, 0, pre, x)
    return guard_chain(q, ri, addr, d, j, pre, cap-pre, m), m if save is not None else None


def bgs_owner(q, seed, gd, ri, ow, next_roots, ds):
    caps, _ = bgs_shape(ri)
    depth, active = (2 if ri == 11 else 4), gd.owners[ri] == ow
    addr, target = gd.pos + (ow << 48), gd.leaves[ri]
    cur, guard, edges = [], None, []
    if ri == 11:
        for pair in range(2):
            a = q.prf(True, ri, addr, pair, 0, seed)
            for j, x in enumerate((a & MASK128, a >> 128), 2*pair):
                end, mid = guard_save(q, ri, addr, 2, j, caps[2], ds[2] if active and j == target else None, x)
                cur.append(end)
                if mid is not None:
                    guard = mid
    else:
        for f in range(16):
            cur.append(red(q.circuit(4, ri, addr, f, 0, 0, (0, next_roots[ow % 16*16+f])), 121))
    for k in range(depth):
        d = depth-1-k
        ends, edge = [], 0
        for j, x in enumerate(cur):
            save = ds[d] if active and j == ((target >> k)^1) else None
            end, mid = guard_save(q, ri, addr, d, j, caps[d], save, x)
            ends.append(end)
            if mid is not None:
                edge = mid
        cur = [red(q.circuit(5, ri, addr, j//2, d, 0, ends[j:j+2]), 120 if (ri, d) == (0, 0) else 121)
               for j in range(0, len(ends), 2)]
        edges.insert(0, edge)
    return cur[0], guard, edges


def bgs_sign_fts(q, seed, gd):
    cur, edges, guard = [], [], None
    for ri in reversed(range(12)):
        ds, roots = round_digits(ri, gd.ranks[ri]), []
        for ow in range(16 if ri == 0 else 256):
            root, g, e = bgs_owner(q, seed, gd, ri, ow, cur, ds)
            roots.append(root)
            if ow == gd.owners[ri]:
                edges = e + edges
                if ri == 11:
                    guard = g
        cur = roots
    auth, idx = [], gd.owners[0]
    for k in range(3):
        auth.append(cur[idx^1])
        cur = [red(q.circuit(6, 0, gd.pos, j//2, k, 0, cur[j:j+2])) for j in range(0, len(cur), 2)]
        idx //= 2
    return tuple(cur), guard, edges, auth+[cur[idx^1]]


def ordered(idx, x, sib):
    return (x, sib) if idx % 2 == 0 else (sib, x)


def bgs_verify_fts(q, gd, p):
    child = 0
    for ri in reversed(range(12)):
        caps, _ = bgs_shape(ri)
        ds, idx = round_digits(ri, gd.ranks[ri]), gd.leaves[ri]
        addr, depth = gd.pos + (gd.owners[ri] << 48), (2 if ri == 11 else 4)
        if ri == 11:
            child = guard_chain(q, 11, addr, 2, idx, caps[2]-ds[2], ds[2], p.step1[0])
        else:
            child = red(q.circuit(4, ri, addr, idx, 0, 0, (0, child)), 121)
        eds = p.chains[ri*4:ri*4+depth]
        for d in reversed(range(depth)):
            cur = guard_chain(q, ri, addr, d, idx, 0, caps[d], child)
            sib = guard_chain(q, ri, addr, d, idx^1, caps[d]-ds[d], ds[d], eds[d])
            child = red(q.circuit(5, ri, addr, idx//2, d, 0, ordered(idx, cur, sib)),
                        120 if (ri, d) == (0, 0) else 121)
            idx //= 2
    idx = gd.owners[0]
    for k, sib in enumerate(p.merkle[:3]):
        child = red(q.circuit(6, 0, gd.pos, idx//2, k, 0, ordered(idx, child, sib)))
        idx //= 2
    return ordered(idx, child, p.merkle[3])


def ht_chain(q, l, tree, lf, ch, start, steps, x):
    for st in range(start, start+steps):
        x = red(q.circuit(0, l, tree, lf, ch, st, (x,)), 121, 146 if st == 0 else 136)
    return x


def ht_leaf(q, seed, l, tree, lf, ds=None, skip=False):
    ends, mids = [], []
    for pair in range((L[l]+1)//2):
        a = q.prf(False, l, tree, lf, pair, seed)
        for ch, x in enumerate((a & MASK128, a >> 128), 2*pair):
            if ch >= L[l]:
                continue
            if ds is None:
                ends.append(ht_chain(q, l, tree, lf, ch, 0, W[l]-1, x))
            else:
                pre = W[l]-1-ds[ch]
                mid = ht_chain(q, l, tree, lf, ch, 0, pre, x)
                mids.append(mid)
                if not skip:
                    ends.append(ht_chain(q, l, tree, lf, ch, pre, ds[ch], mid))
    if skip:
        return None, mids
    return red(q.circuit(1, l, tree, lf, 0, 0, ends)), mids


def pad_leaf(q, seed, l, tree, lf):
    raw = q.prf(False, l, tree, lf, 0, seed)
    return red(q.circuit(1, l, tree, lf, 0, 0, (raw & MASK128, raw >> 128)))


def pad_base(l):
    return 6 if l == 3 else 5


def pad_index(l, k):
    return (1 << (H[l]-k)) - 1


@dataclass
class PadInputs:
    left: int
    base_path: list
    sibling: list

    @classmethod
    def of_nodes(cls, l, get):
        heights = range(pad_base(l), H[l])
        return cls(get(H[l]-1, 0), [get(k, pad_index(l, k)) for k in heights],
                   [get(k, pad_index(l, k)-1) for k in heights[:-1]])


@dataclass
class PadSpine:
    tweak: int
    path: list

    def lookup(self, l, k, j, ordinary):
        offset = k-pad_base(l)
        if 0 <= offset < len(self.path) and j == pad_index(l, k):
            return self.path[offset]
        return ordinary


class Exhausted(Exception):
    """Strict PadResult.exhausted: distinct from a failed WOTS counter search."""


def search_pad(q, l, tree, inputs, log):
    modulus = 161 if l == 3 else 256
    for start in range(TRIALS):
        if start == 0:
            path = inputs.base_path
        else:
            path = [inputs.base_path[0] ^ start]
            for n, sibling in enumerate(inputs.sibling):
                k = pad_base(l)+n
                path.append(q.join(l, tree, pad_index(l, k)//2, k, sibling, path[n]))
        if path[-1] % modulus == inputs.left % modulus:
            log.append((l, tree, start))
            return PadSpine(start, path)
    raise Exhausted


def build_l3_heap(q, seed, root, searched, log):
    cur = [ht_leaf(q, seed, 3, 0, f)[0] if f < N[3] else pad_leaf(q, seed, 3, 0, f) for f in range(512)]
    hp = [cur]
    for k in range(8):
        cur = [q.join(3, 0, j//2, k, cur[j], cur[j+1]) for j in range(0, len(cur), 2)]
        hp.append(cur)
    i = PadInputs.of_nodes(3, lambda k, j: hp[k][j])
    w = search_pad(q, 3, 0, i, log) if 3 in searched else PadSpine(0, i.base_path)
    frozen = [[w.lookup(3, k, j, x) for j, x in enumerate(row)] for k, row in enumerate(hp)]
    return frozen, q.raw_join(3, 0, 0, 8, *frozen[8]) if root else None


def ht_subtree_cap(q, seed, l, tree, lf, ds, sib, a0, h, base, enabled):
    if h == 0:
        if base == sib:
            return (a0, [], None), []
        if base >= N[l]:
            return (pad_leaf(q, seed, l, tree, base), [], None), []
        raw, mids = ht_leaf(q, seed, l, tree, base, ds if base == lf else None)
        return (raw, [], mids if base == lf else None), []
    half = 1 << (h-1)
    (x, ax, sx), cx = ht_subtree_cap(q, seed, l, tree, lf, ds, sib, a0, h-1, base, enabled)
    (y, ay, sy), cy = ht_subtree_cap(q, seed, l, tree, lf, ds, sib, a0, h-1, base+half, enabled)
    j = base//(1 << h)
    nd = q.join(l, tree, j, h-1, x, y)
    cap = cx + cy
    if enabled and pad_base(l) <= h < H[l] and j in (pad_index(l, h), pad_index(l, h)-1):
        cap.append(((h, j), nd))
    if base <= lf < base+2*half:
        return ((nd, ax+[y], sx) if lf < base+half else (nd, ay+[x], sy)), cap
    return (nd, [], None), cap


def step1_idx(l, ds):
    return next((j for j, d in enumerate(ds) if d == W[l]-2), 0)


def sign_ht_layer(q, seed, hp, gd, l, pair, searched, log, total):
    tree, lf = gd.pos >> (OFF[l]+H[l]), gd.ht[l]
    sib = lf^1
    a0 = hp[0][sib] if l == 3 else ht_leaf(q, seed, l, tree, sib)[0]
    a0_rem, target = divmod(a0, T[l])
    for ctr in range(CAP[l]):
        hit = decode_hwots(l, q.hwots(l, tree, lf, ctr, *pair))
        if hit is not None and hit[1] == target:
            ds = unrank_wots(l, hit[0])
            break
    else:
        return None
    if l < 3:
        k, half = H[l]-1, 1 << (H[l]-1)
        def walk(base):
            return ht_subtree_cap(q, seed, l, tree, lf, ds, sib, a0, k, base, l in searched)
        (x, ax, sx), cx = walk(0)
        (y, ay, sy), cy = walk(half)
        chs = sx if lf < half else sy
        auth = ax+[y] if lf < half else ay+[x]
        if l in searched:
            caps = dict(cx+cy)
            assert len(caps) == len(cx+cy) == 2*(H[l]-pad_base(l))
            inputs = PadInputs.of_nodes(l, lambda h, j: caps[h, j])
            try:
                w = search_pad(q, l, tree, inputs, log)
            except Exhausted:
                if not total:
                    raise
            else:
                auth = [w.lookup(l, h, (lf >> h)^1, nd) for h, nd in enumerate(auth)]
                y = w.lookup(l, k, 1, y)
        auth_after_0 = auth[1:]
    else:
        _, chs = ht_leaf(q, seed, 3, 0, lf, ds, True)
        auth_after_0 = [hp[h][(lf >> h)^1] for h in range(1, 8)]
        x = y = 0
    j = step1_idx(l, ds)
    return ctr, a0_rem, chs[j], chs[:j]+chs[j+1:], auth_after_0, x, y


@dataclass
class ParsedSig:
    r: int
    r_ht: list
    auth_top_rem: int
    auth0_rem: list
    step1: list
    chains: list
    merkle: list


@dataclass(frozen=True)
class Wire:
    searched: tuple

    @property
    def holes(self):
        return tuple(2565 if l == 3 else 15*(134+(12+9*l)) for l in self.searched)

    def short(self, j):
        return 15*(134+j) in self.holes

    def normalize_opening(self, p):
        return ParsedSig(p.r, p.r_ht, p.auth_top_rem//161, p.auth0_rem, p.step1, p.chains,
                         [x & ~255 if self.short(j) else x for j, x in enumerate(p.merkle)])

    @staticmethod
    def stage_normalized(p):
        return ParsedSig(p.r, p.r_ht, 256*p.auth_top_rem, p.auth0_rem, p.step1, p.chains, p.merkle)

    @staticmethod
    def encode_sig(p):
        cl = p.step1+p.chains
        mid = sum(((x >> 120) & 1) << k for k, x in enumerate(cl))
        carry = [p.auth_top_rem, *p.auth0_rem]
        digits = [*p.r_ht, *(v >> 104 for v in carry), mid >> 128,
                  *(v >> 121 for v in cl), *(v >> 120 for v in p.merkle)]
        assert len(digits) == len(RADICES) == 181
        z = 0
        for radix, d in reversed(list(zip(RADICES, digits))):
            assert 0 <= d < radix
            z = d + radix*z
        wide = (b"".join(le(v & MASK120, 15) for v in cl+p.merkle)
                + b"".join(le(v & MASK104, 13) for v in carry)
                + le(p.r, 12) + le(mid & MASK128, 16) + le(z, 167))
        assert len(wide) == WIDE
        return wide

    def compact_wide(self, wide):
        def lift_byte(b):
            for h in self.holes:
                b = b if b < h else b+1
            return b
        return bytes(wide[lift_byte(b)] for b in range(WIDE-len(self.holes)))

    def expand_wide(self, sig):
        def lower_byte(b):
            for h in reversed(self.holes):
                if b == h:
                    return None
                b = b if b < h else b-1
            return b
        return bytes(0 if (c := lower_byte(b)) is None else sig[c] for b in range(WIDE))

    def encode_normalized(self, p):
        return self.compact_wide(self.encode_sig(self.stage_normalized(p)))

    def encode_compact(self, p):
        wide_for_pack = ParsedSig(p.r, p.r_ht, 256*(p.auth_top_rem//161), p.auth0_rem,
                                  p.step1, p.chains, p.merkle)
        return self.compact_wide(self.encode_sig(wide_for_pack))

    def decode_compact(self, sig):
        if len(sig) != WIDE-len(self.holes):
            return None
        wide = self.expand_wide(sig)
        def read(off, n):
            return int.from_bytes(wide[off:off+n], "little")
        z, digits = read(2658, 167), []
        for rad in RADICES:
            z, d = divmod(z, rad)
            digits.append(d)
        if z:
            return None
        mid = read(2642, 16) + (digits[9] << 128)
        def chain_at(i):
            return read(15*i, 15) + (((mid >> i) & 1) << 120) + (digits[10+i] << 121)
        def carry_at(c):
            return read(2565+13*c, 13) + (digits[4+c] << 104)
        staged_top = carry_at(0)
        assert staged_top % 256 == 0
        return ParsedSig(read(2630, 12), digits[:4], staged_top//256, [carry_at(l+1) for l in range(4)],
                         [chain_at(i) for i in range(5)], [chain_at(5+i) for i in range(129)],
                         [read(15*(134+j), 15) + (digits[144+j] << 120) for j in range(37)])


def keygen(q, sk, wire, log):
    try:
        _, raw = build_l3_heap(q, sk >> 128, True, wire.searched, log)
    except Exhausted:
        return None
    return le(raw & MASK128, 16)


def sign_attempt(q, seed, hp, r, gd, wire, trace, total):
    top_sib = hp[8][1 if gd.ht[3]//256 == 0 else 0]
    pair, guard, edges, merkle = bgs_sign_fts(q, seed, gd)
    ct, ar, step = [], [], [guard]
    for l in range(4):
        out = sign_ht_layer(q, seed, hp, gd, l, pair, wire.searched, trace["searches"], total)
        if out is None:
            return l, None
        ctr, rem, s1, cs, ms, x, y = out
        ct.append(ctr)
        ar.append(rem)
        step.append(s1)
        edges.extend(cs)
        merkle.extend(ms)
        pair = x, y
    p = ParsedSig(r, ct, top_sib//TMSG, ar, step, edges, merkle)
    trace.update(full=p, top_sib=top_sib, leaves=gd.ht)
    return None, wire.encode_compact(p)


def sign(q, sk, msg, wire, trace, *, plain=False):
    seed = sk >> 128
    trace["searches"] = []
    try:
        hp, _ = build_l3_heap(q, seed, False, wire.searched, trace["searches"])
        r0 = q.message(2, sk & MASK128, msg) & MASK96
        bad3, bad2, rejects = set(), set(), 0
        for trial in range(1 << 26):
            r = (r0+trial) & MASK96
            g = decode_hmsg_carry(q.message(3, r, msg))
            if g is None:
                continue
            gd, carry = g
            f2, f3 = gd.ht[2:]
            if carry != hp[8][1 if f3//256 == 0 else 0] % TMSG:
                continue
            if not plain and (f3 in bad3 or (f3, f2) in bad2):
                continue
            failed, sig = sign_attempt(q, seed, hp, r, gd, wire, trace, plain)
            if sig is not None:
                trace["salt_trial"] = trial
                return sig
            if not plain:
                if failed == 3:
                    bad3.add(f3)
                elif failed == 2:
                    bad2.add((f3, f2))
                rejects += 1
                if rejects > 19:
                    break
    except Exhausted:
        pass
    return None


def restore_top(qp, x, r):
    d = 22 * (x % 161 + 161 - r % 161) % 161
    v = (161*qp+d)*TMSG+r
    return v if v < M else None


def verify(q, pk, msg, sig, wire, restored):
    p = wire.decode_compact(sig)
    if p is None:
        return False
    res = decode_hmsg_carry(q.message(3, p.r, msg))
    if res is None:
        return False
    gd, carry_msg = res
    pair = bgs_verify_fts(q, gd, p)
    for l in range(4):
        lf, tree = gd.ht[l], gd.pos >> (OFF[l]+H[l])
        hit = decode_hwots(l, q.hwots(l, tree, lf, p.r_ht[l], *pair))
        if hit is None:
            return False
        rank, carry = hit
        a0 = p.auth0_rem[l]*T[l]+carry
        if a0 >= M:
            return False
        ds = unrank_wots(l, rank)
        s1, off, ends = step1_idx(l, ds), (46, 67, 88, 108)[l], []
        for ch, d in enumerate(ds):
            if ch == s1:
                mid = p.step1[1+l]
            else:
                mid = p.chains[off]
                off += 1
            ends.append(ht_chain(q, l, tree, lf, ch, W[l]-1-d, d, mid))
        x = red(q.circuit(1, l, tree, lf, 0, 0, ends))
        base, last = (4, 13, 22, 30)[l], H[l]-1
        auth = [a0]+p.merkle[base:base+last-1]
        idx = lf
        for k, sib in enumerate(auth):
            x = q.join(l, tree, idx//2, k, *ordered(idx, x, sib))
            idx //= 2
        if l < 3:
            y0 = p.merkle[base+last-1]
            y = y0 | (x & 255) if l in wire.searched else y0
            restored[l] = y
            pair = ordered(idx, x, y)
        else:
            y = restore_top(p.auth_top_rem, x, carry_msg)
            if y is None:
                return False
            restored[l] = y
            raw = q.raw_join(3, 0, 0, 8, *ordered(lf//256, x, y))
            return le(raw & MASK128, 16) == pk


def check_constants(wire):
    cert = json.loads((ROOT/"docs/constants.json").read_text())
    row = next(cert[tag] for tag in ("primary", "fallback") if tuple(cert[tag]["searched"]) == wire.searched)
    assert (WIDE, TRIALS, HIT, TMSG, M) == (row["WIDE_BYTES"], cert["R"], cert["K_HIT_144"], cert["HMSG_T_MSG"], cert["M"])
    assert (list(RADICES), list(wire.holes), WIDE-len(wire.holes)) == (row["smallRadList"], row["holes"], row["S_BYTES"])
    for l, want in enumerate(row["layers"]):
        assert (V[l], RANKS[l], T[l], CAP[l], AUTH_HI[l]) == tuple(
            want[k] for k in ("htV", "N_HTX", "htCarryT", "htMaxCtr", "htAuth0HiRadix"))
        assert T[l] == M//RANKS[l] and HIT*RANKS[l] == want["N_ACC"]
        assert -(-M//T[l]) == want["htAuth0RemLim"]
        assert (1 << 175)//RANKS[l] == int(want["htBarrettM"], 16)
        w, n, v = W[l], L[l], V[l]
        assert dp_cnt(w, n, 0, v)+dp_cnt(w, n, 1, v) == RANKS[l]
    assert (nat("VERIFY_COMPS"), nat("KEYGEN_COMPS")) == (row["VERIFY_COMPS"], row["KEYGEN_COMPS_base"])
    assert (-(-M//TMSG), -(-M//(161*TMSG))) == (row["authTopRemLim"], row["wireQuotientLim"])
    table = [0]
    for s0 in range(V[0]+1):
        for c in (0, 1):
            table.append(table[-1]+dp_cnt(W[0], 11, c, s0)*count_half(W[0], 11, 1-c, V[0]-s0, False))
    witness = cert["cumulative_A"][str(V[0])]
    assert table == witness["entries"] and table[-1] == RANKS[0]
    assert hashlib.sha256(b"".join(le(n, 16) for n in table)).hexdigest() == witness["sha256_u128le"]
    return row


def check_vectors():
    import math
    wire = Wire(SEARCHED)
    row = check_constants(wire)
    sk = msg = 0
    # Recording is independent for each program; the top is built twice.
    q = Queries()
    kg_log = []
    pk = keygen(q, sk, wire, kg_log)
    kg = q.blocks
    q = Queries()
    trace = {}
    sig = sign(q, sk, msg, wire, trace)
    sg = q.blocks
    q = Queries()
    restored = {}
    assert verify(q, pk, msg, sig, wire, restored)
    vf = q.blocks
    assert q.calls == 2294
    p = trace["full"]
    assert [restored[i] for i in range(4)] == [p.merkle[12], p.merkle[21], p.merkle[29], trace["top_sib"]]
    assert wire.decode_compact(sig) == wire.normalize_opening(p)
    assert wire.encode_normalized(wire.decode_compact(sig)) == sig
    if wire.searched == (0, 1, 3):
        assert pk.hex() == "a1e6d982b8b63fd228185be2b9b1d400"
        assert len(sig) == 2822 and hashlib.sha256(sig).hexdigest() == "67a6d1beb7ea18712f974b60957f1e55eb3a86839123c5ece54ecba0c76e8f6b"
        assert kg_log == [(3, 0, 10)] and trace["searches"] == [*kg_log, (0, 51931383, 0), (1, 50714, 250)]
        assert (trace["salt_trial"], trace["leaves"], p.r_ht) == (364673, (916, 247, 26, 99), [23013, 8146, 43205, 15115])
        assert (kg, sg, vf) == (392659, 3859301, 2314)
    print(f"sha256 pk={pk.hex()} signature[{len(sig)}]={hashlib.sha256(sig).hexdigest()}")
    print(f"searches={trace['searches']} salt_trial={trace['salt_trial']} leaves={trace['leaves']} counters={p.r_ht}")
    print(f"blocks keygen/sign/verify={kg}/{sg}/{vf}", flush=True)

    z = Queries(lambda _: bytes(32))
    log = []
    assert keygen(z, sk, wire, log) == bytes(16) and z.blocks == 392639
    z.blocks = 0
    assert sign(z, sk, msg, wire, {}) == bytes(row["S_BYTES"]) and z.blocks == 3404129
    z.blocks = 0
    assert verify(z, bytes(16), msg, bytes(row["S_BYTES"]), wire, {}) and z.blocks == 2314
    print("zero hash: zero key and signature; blocks keygen/sign/verify=392639/3404129/2314", flush=True)

    for w in (Wire((0, 1, 3)), Wire((0, 3))):
        c = check_constants(w)
        width = c["S_BYTES"]
        raw = bytes((i*19+37) % 256 for i in range(WIDE))
        kept = w.compact_wide(raw)
        assert kept == bytes(b for i, b in enumerate(raw) if i not in c["holes"])
        assert w.expand_wide(kept) == bytes(0 if i in c["holes"] else b for i, b in enumerate(raw))
        assert w.decode_compact(kept[:-1]) is None
        product = math.prod(RADICES)
        assert product == c["SMALL_PROD_CERT"] and product < 1 << 1336
        first_invalid = bytes(width-167)+le(product, 167)
        assert w.decode_compact(first_invalid) is None
        assert w.encode_normalized(w.decode_compact(bytes(width-167)+le(product-1, 167))) == bytes(width-167)+le(product-1, 167)
    # A valid SMALL can still name the unused tail of a carry bucket.
    from dataclasses import replace
    zsig = bytes(row["S_BYTES"])
    blank = wire.decode_compact(zsig)
    for malformed, expected in ((replace(blank, auth_top_rem=-(-M//(161*TMSG))), 2313),
                                (replace(blank, auth0_rem=[-(-M//T[0]), 0, 0, 0]), 527)):
        q = Queries(lambda _: bytes(32))
        assert not verify(q, bytes(16), msg, wire.encode_normalized(malformed), wire, {})
        assert q.blocks == expected
    for y in (0, 160, 161, TMSG-1, TMSG, 161*TMSG-1, 161*TMSG, M-1, M):
        qp, r = y//TMSG//161, y % TMSG
        assert restore_top(qp, y % 161, r) == (y if y < M else None)
    print("both compact layouts, strict SMALL and top range boundaries: passed", flush=True)


def check_spines():
    # A scripted last-site answer forces the last permitted nonzero trial to win.
    # The lower levels forward their right operand; each frame still has the real address.
    for l in SEARCHED:
        b, last = pad_base(l), H[l]-1
        c = last-b
        inputs = PadInputs(7, [0]*c+[8], [0]*c)
        def last_hit(frame):
            hdr = int.from_bytes(frame[:8], "little")
            child = int.from_bytes(frame[32:48], "little")
            k = (hdr >> 28) % 32
            assert (hdr >> 16) % 4096 == pad_index(l, k)//2
            assert k == b+(meter.calls-1) % c
            if k == last-1:
                child = 7 if child == TRIALS-1 else 8
            return le(child, 32)
        meter = Queries(last_hit)
        w = search_pad(meter, l, 0, inputs, [])
        assert w.path == [TRIALS-1]*c+[7] and w.tweak == TRIALS-1
        assert meter.blocks == meter.calls == c*(TRIALS-1)

        # Ordinary toy leaves allow an independent climb from every real leaf,
        # in particular on both sides of every selected-sibling height boundary.
        q = Queries()
        cur = list(range(1 << H[l]))
        levels = [cur]
        for k in range(last):
            cur = [q.join(l, 0, j//2, k, cur[j], cur[j+1]) for j in range(0, len(cur), 2)]
            levels.append(cur)
        inp = PadInputs.of_nodes(l, lambda k, j: levels[k][j])
        w = search_pad(q, l, 0, inp, [])
        for f in range(N[l]):
            touched, x, j = [], levels[0][f], f
            for k in range(last+1):
                sib = j^1
                if k >= b and sib == pad_index(l, k):
                    touched.append(k)
                y = w.lookup(l, k, sib, levels[k][sib])
                if k < last:
                    x = q.join(l, 0, j//2, k, *ordered(j, x, y))
                    j //= 2
            assert len(touched) == 1 and x == w.lookup(l, last, j, levels[last][j])
            if l == 3:
                assert restore_top(y//TMSG//161, x, y % TMSG) == y
            else:
                assert (y & ~255) | (x & 255) == y
    print("last-trial search and every live leaf's frozen sibling/half: passed")


def check_failures():
    # This one physical site gives L=0 and Y=1 for all trials, including zero.
    # Testing at the top and both lower sites distinguishes a structural stop
    # from a WOTS reject, a memo insertion, or an extra message PRF.
    w = Wire((0, 1, 3))
    for l in (3, 0, 1):
        bad_header = header(0, 2, l, 1, H[l]-2, 0, 0)
        def raw(frame):
            return le(int(int.from_bytes(frame[:8], "little") == bad_header), 32)
        q = Queries(raw)
        if l == 3:
            assert keygen(q, 0, w, []) is None and (q.calls, q.blocks) == (455612, 458172)
            q = Queries(raw)
        assert sign(q, 0, 0, w, {}) is None
        expected = 458172 if l == 3 else 392638+2+573214+(l+1)*(941+1+933777)+4*(TRIALS-1)
        assert q.blocks == expected
        plain_sig = sign(Queries(raw), 0, 0, w, {}, plain=True)
        assert (plain_sig is None) == (l == 3)
        if l == 1:
            fb = Wire((0, 3))
            q = Queries(raw)
            key = keygen(q, 0, fb, [])
            sig = sign(q, 0, 0, fb, {})
            assert len(sig) == 2823 and fb.decode_compact(sig).merkle[21] & 255 == 1
            assert verify(q, key, 0, sig, fb, {})
    print("strict top/lower exhaustion and fallback with a nonzero retained byte: passed")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--failures", action="store_true", help="also run forced full-program exhaustion and fallback")
    args = parser.parse_args()
    check_vectors()
    check_spines()
    if args.failures:
        check_failures()
