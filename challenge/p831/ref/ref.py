#!/usr/bin/env python3
"""Python reference for the M167_2832 ideal programs and the top-only pilot.

Coordinates in source comments are relative to submission/ShrincsGolfCandidate/M167_2832
unless attributed to the organizer or docs/. Inject Oracle(lambda frame: digest_bytes)
to inspect the same frames, answers, order and charges as the SHA-256 driver.
"""
import argparse
from dataclasses import asdict
import hashlib
import json

if __package__:  # import work.ref.ref from the workspace root
    from . import wire
    from .codes import H, OFFSET, L, W, T, T_MSG, MAX_CTR, decode_hmsg, hwots_rank, unrank_wots, step1_index
    from .codec import ParsedSig, SIZE, encode, decode, reconstruct, restore_top
    from .forest import sign_fts, verify_fts
    from .trees import build_tree, SearchExhausted, postorder, ht_leaf, ht_chain, climb, public_root, ordered
else:  # standalone driver or import ref with work/ref on sys.path
    import wire
    from codes import H, OFFSET, L, W, T, T_MSG, MAX_CTR, decode_hmsg, hwots_rank, unrank_wots, step1_index
    from codec import ParsedSig, SIZE, encode, decode, reconstruct, restore_top
    from forest import sign_fts, verify_fts
    from trees import build_tree, SearchExhausted, postorder, ht_leaf, ht_chain, climb, public_root, ordered

Oracle = wire.Oracle

R_MASK = (1 << 97)-1
FUEL, REJ_CAP = 1 << 26, 19  # Params.lean:36-41
CHAIN_OFF, MERKLE_OFF = (46, 67, 88, 108), (4, 13, 22, 30)  # Scheme.lean:705-716


def _oracle(oracle):  # Scheme.lean:35,46-52; adapter for the RULES.md:69 oracle
    if isinstance(oracle, Oracle):
        return oracle
    return Oracle() if oracle is None else Oracle(oracle)


def _input(value, size):  # organizer RULES.md:32-39; Params.lean:416-418
    if not isinstance(value, bytes) or len(value) != size:
        raise ValueError(f"expected {size} bytes")
    return value


def tree(layer, address, sk, variant="accepted", oracle=None, order="heap"):
    """Scheme.lean:480-515,526-554; SPEC.md:21,59. Raises SearchExhausted on no winner."""
    seed = int.from_bytes(_input(sk, 32)[16:], "little")
    return build_tree(_oracle(oracle), seed, layer, address, variant, order)


def keygen(variant, sk, oracle=None, trace=None):  # Scheme.lean:506-520; SPEC.md:21-23,33
    h = _oracle(oracle)
    try:
        top = tree(3, 0, sk, variant, h)
    except SearchExhausted:
        if trace is not None:
            trace.update(failure="top search exhausted", t=None)
        return None
    if trace is not None:
        trace.update(halves=top.halves, t=top.winner.t if top.winner is not None else None)
    with h.phase("keygen.root"):
        return public_root(h, top.halves)


def sign_attempt(h, seed, top, r, gd):  # Scheme.lean:567-598,601-634
    with h.phase("sign.bgs"):
        pair, guard, edges, bgs_path = sign_fts(h, seed, gd)
    opposite = top.halves[(gd.ht[3] >> 8) ^ 1]
    p = ParsedSig(r, [], opposite // T_MSG, [], [guard], edges, bgs_path)
    for ly, lf in enumerate(gd.ht):
        addr = gd.pos >> (OFFSET[ly]+H[ly])
        with h.phase(f"sign.ht{ly}.sibling"):
            sib = top.leaf(lf ^ 1) if ly == 3 else ht_leaf(h, seed, ly, addr, lf ^ 1)[0]
        q0, target = divmod(sib, T[ly])
        with h.phase(f"sign.ht{ly}.grind"):
            for ctr in range(MAX_CTR[ly]):
                rc = hwots_rank(ly, h(wire.hwots(ly, addr, lf, ctr, *pair)), target)
                if rc is not None:
                    break
            else:
                return None, ly
        digits = unrank_wots(ly, rc[0])
        with h.phase(f"sign.ht{ly}.build"):
            if ly == 3:
                _, mids = ht_leaf(h, seed, ly, 0, lf, digits, skip=True)
                auth = top.opening(lf)[1:-1]
            else:
                pair, path, mids = postorder(h, seed, ly, addr, lf, digits, sib)
                auth = path[1:]
        s1 = step1_index(ly, digits)
        p.step1.append(mids.pop(s1))
        p.chains.extend(mids)
        p.merkle.extend(auth)
        p.rHt.append(ctr)
        p.auth0Rem.append(q0)
    return p, None


def sign(variant, sk, msg, oracle=None, trace=None):  # Scheme.lean:636-659,677-683,695-696
    """Return wire bytes or None. No keygen cache or final top hash is used by signing."""
    h = _oracle(oracle)
    sk, msg = _input(sk, 32), _input(msg, 32)
    seed, sk_prf = int.from_bytes(sk[16:], "little"), int.from_bytes(sk[:16], "little")
    try:
        top = build_tree(h, seed, 3, 0, variant)
    except SearchExhausted:
        if trace is not None:
            trace.update(failure="top search exhausted", t=None)
        return None
    with h.phase("sign.salt"):
        r0 = h(wire.message_frame(2, sk_prf, msg)) & R_MASK
    targets = (top.halves[1] % T_MSG, top.halves[0] % T_MSG)
    if trace is not None:
        trace.update(r0=r0, t=top.winner.t if top.winner is not None else None,
                     targets_by_leaf_side=targets, attempts=[], memo_skips=0)
    trial, rejected, bad3, bad2 = 0, 0, set(), set()
    while trial < FUEL:
        with h.phase("sign.message"):
            while trial < FUEL:
                r = (r0+trial) & R_MASK
                trial += 1
                gd = decode_hmsg(h(wire.message_frame(3, r, msg)), targets)
                if gd is None:
                    continue
                lf2, lf3 = gd.ht[2:]
                if lf3 not in bad3 and (lf3, lf2) not in bad2:
                    break
                if trace is not None:
                    trace["memo_skips"] += 1
            else:
                break
        p, failed = sign_attempt(h, seed, top, r, gd)
        if trace is not None:
            trace["attempts"].append(dict(trial=trial-1, r=r, pos=gd.pos, failed_layer=failed))
        if p is not None:
            if trace is not None:
                trace.update(wide_sha256=hashlib.sha256(encode(p)).hexdigest(), authTopRem=p.authTopRem)
            return encode(p, variant)
        if failed == 3:
            bad3.add(lf3)
        if failed == 2:
            bad2.add((lf3, lf2))
        rejected += 1
        if rejected > REJ_CAP:
            break
    if trace is not None:
        trace["failure"] = "attempt limit" if rejected > REJ_CAP else "message fuel exhausted"
    return None


def verify(variant, pk, msg, sig, oracle=None, trace=None):  # Scheme.lean:718-802; SPEC.md:29
    h = _oracle(oracle)
    pk, msg = _input(pk, 16), _input(msg, 32)
    p = decode(sig, variant)
    if p is None:
        return False
    with h.phase("verify.message"):
        gd = decode_hmsg(h(wire.message_frame(3, p.r, msg)))
    if gd is None:
        return False
    if variant == "accepted":
        auth_top = reconstruct(p.authTopRem, gd.carry, T_MSG)  # early check: Scheme.lean:787
        if auth_top is None:
            return False
    with h.phase("verify.bgs"):
        pair = verify_fts(h, gd, p)
    if trace is not None:
        trace.update(digest=asdict(gd), bgs_pair=pair, bgs_auth=p.merkle[:4], layers=[])
    for ly, lf in enumerate(gd.ht):
        addr = gd.pos >> (OFFSET[ly]+H[ly])
        with h.phase(f"verify.ht{ly}"):
            rc = hwots_rank(ly, h(wire.hwots(ly, addr, lf, p.rHt[ly], *pair)))
            if rc is None:
                return False
            rank, carry = rc
            auth0 = reconstruct(p.auth0Rem[ly], carry, T[ly])
            if auth0 is None:
                return False
            digits = unrank_wots(ly, rank)
            off, length = CHAIN_OFF[ly], L[ly]
            mids = p.chains[off:off+length-1]
            mids.insert(step1_index(ly, digits), p.step1[ly+1])
            ends = [ht_chain(h, ly, addr, lf, ch, W[ly]-1-d, W[ly]-1, mid)
                    for ch, (mid, d) in enumerate(zip(mids, digits))]
            leaf = wire.merkle(h(wire.wots_leaf(ly, addr, lf, ends)))
            off, k = MERKLE_OFF[ly], H[ly]-1
            path = [auth0] + p.merkle[off:off+k-1]
            x = climb(h, ly, addr, lf, leaf, path)
            if ly < 3:
                y = p.merkle[off+k-1]
            elif variant == "pilot":
                y = restore_top(p.authTopRem, x, gd.carry)  # eight joins already charged
                if y is None:
                    return False
            else:
                y = auth_top
            pair = ordered(lf >> k, x, y)
            if trace is not None:
                trace["layers"].append(dict(layer=ly, address=addr, leaf=lf, leaf_node=leaf,
                                            counter=p.rHt[ly], rank=rank, digits=digits,
                                            auth0_quotient=p.auth0Rem[ly], auth0_residue=carry,
                                            path=path+[y], own_half=x, ordered_pair=pair))
    with h.phase("verify.root"):
        result = public_root(h, pair)
    if trace is not None:
        trace.update(public_key=result.hex(), top_residue=gd.carry,
                     wire_top_quotient=p.authTopRem, restored_top_quotient=y // T_MSG)
    return result == pk


def main():  # CLI for Scheme.lean:518,695,779 and docs/SPEC.md:59
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("operation", choices=("tree", "keygen", "sign", "verify", "decode"))
    ap.add_argument("variant", choices=SIZE)
    ap.add_argument("--sk", type=bytes.fromhex, default=bytes(32), help="32 bytes hex (default all zero)")
    ap.add_argument("--msg", type=bytes.fromhex, default=bytes(32), help="32 bytes hex (default all zero)")
    ap.add_argument("--pk", type=bytes.fromhex)
    ap.add_argument("--sig", type=bytes.fromhex)
    ap.add_argument("--layer", type=int, default=3)
    ap.add_argument("--address", type=int, default=0)
    ap.add_argument("--order", choices=("heap", "stream"), default="heap")
    ap.add_argument("--oracle", choices=("sha256", "zero"), default="sha256")
    a = ap.parse_args()
    h = Oracle() if a.oracle == "sha256" else Oracle(lambda _: bytes(32))
    v, tr, result = a.variant, {}, None
    if a.operation == "tree":
        try:
            built = tree(a.layer, a.address, a.sk, v, h, a.order)
            result = dict(halves=built.halves, winner=asdict(built.winner) if built.winner else None)
        except SearchExhausted:
            tr["failure"] = "top search exhausted"
    elif a.operation == "keygen":
        result = keygen(v, a.sk, h, tr)
    elif a.operation == "sign":
        result = sign(v, a.sk, a.msg, h, tr)
    elif a.sig is None or (a.operation == "verify" and a.pk is None):
        ap.error("decode requires --sig; verify requires --pk and --sig")
    elif a.operation == "decode":
        p = decode(a.sig, v)
        result = None if p is None else asdict(p)
    else:
        result = verify(v, a.pk, a.msg, a.sig, h, tr)
    print(json.dumps(dict(result=result.hex() if isinstance(result, bytes) else result,
                          counts=h.counts(), trace=tr), indent=2))


if __name__ == "__main__":
    main()
