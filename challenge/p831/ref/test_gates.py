#!/usr/bin/env python3
"""Executable codec and adversarial-oracle fixtures from docs/SPEC.md:59-61."""
import argparse
from collections import Counter
from dataclasses import asdict, replace
import hashlib
from time import perf_counter

import ref
import wire
from codes import M, N, NM5, T_MSG, V, bgs_digits, suffix_count, CAPS, E, rank_wots, split_counts
from codec import P, compact, expand
from fixtures import VECTORS, fixture
from trees import TRIALS

ZERO = bytes(32)
PK = bytes(16)


def codec_vector():  # Codec.lean:162-179,315-373; FracCodec.lean:105; SPEC.md:27,61
    prefix = bytes((37*i+11) % 256 for i in range(2658))
    wide = prefix + (P-1).to_bytes(174, "little")
    pilot = compact(wide)
    a, b = ref.decode(wide), ref.decode(pilot, "pilot")
    assert ref.encode(a) == wide and ref.encode(b) == expand(pilot)
    assert b == replace(a, authTopRem=a.authTopRem & ~255)
    assert ref.encode(b, "pilot") == pilot and pilot == wide[:2565] + wide[2566:]
    # Lean encodeSig is total for typed ParsedSig, even outside the Encodable predicate.
    empty = ref.decode(bytes(2832))
    overflow = replace(empty, rHt=[ref.MAX_CTR[0], 0, 0, 0])
    assert ref.decode(ref.encode(overflow)) == replace(empty, rHt=[0, 1, 0, 0])
    assert ref.encode(replace(empty, rHt=[1 << 1392, 0, 0, 0])) == bytes(2832)
    # Independent check on the same raw bytes using SPEC's published 2,828 digest.
    v = int.from_bytes(wide, "little")
    for bit, width in ((20520, 10), (18600, 11), (17520, 11)):
        v = (v & ((1 << bit)-1)) | (v >> (bit+width) << bit)
    control = hashlib.sha256(v.to_bytes(2828, "little")).hexdigest()
    assert control == "764e0cafc96533c1a483fcd9440ec163b41d013783fe70df84c3f3a1e1abc53d"
    return dict(P=P, wide=wide.hex(), pilot=pilot.hex(), removed_byte=wide[2565],
                wide_sha256=hashlib.sha256(wide).hexdigest(), pilot_sha256=hashlib.sha256(pilot).hexdigest(),
                spec_2828_control_sha256=control, wide_decoded=asdict(a), pilot_decoded=asdict(b))


class ScriptedSearch:
    """A function of complete input bytes. The counters only observe it, never select its answer."""
    def __init__(self, mode):  # Wire.lean:203-204; docs/SPEC.md:21,61
        self.mode = mode
        self.addr6 = wire.PAIR(wire.header(0, 2, 3, 3, 6), 0)
        self.addr7 = wire.PAIR(wire.header(0, 2, 3, 1, 7), 0)
        self.first_calls = self.second_calls = 0
        self.second_frames = Counter()

    def __call__(self, frame):  # docs/SPEC.md:21,61; merkleNodeOf, Params.lean:101
        # D=0, left=0, spine mates=0. Return small raw values so reductions are identities.
        addr = frame[:16]
        if addr == self.addr6:
            self.first_calls += 1
            t = int.from_bytes(frame[32:48], "little")
            middle = 0 if self.mode == "repeat" and t == 1 else t
            return middle.to_bytes(32, "little")
        if addr == self.addr7:
            self.second_calls += 1
            if self.mode == "repeat":
                self.second_frames[frame] += 1
            middle = int.from_bytes(frame[32:48], "little")
            hit = (self.mode == "last" and middle == TRIALS-1) or (self.mode == "repeat" and middle == 2)
            return int(not hit).to_bytes(32, "little")
        return ZERO


def search_cases():  # Scheme.lean:506-519,677-683 + docs/SPEC.md:21-23,33-35,61
    cases = {}
    for mode, want in (("last", TRIALS-1), ("exhausted", None), ("repeat", 2)):
        backend, tr = ScriptedSearch(mode), {}
        h = ref.Oracle(backend)
        pk = ref.keygen("pilot", ZERO, h, tr)
        extra = 2*(TRIALS-1 if want is None else want)
        assert tr["t"] == want and h.blocks == 392638+extra+(want is not None)
        assert backend.first_calls == backend.second_calls == extra//2+1
        assert pk == (None if want is None else PK)
        row = dict(oracle=mode, t=want, public_key=None if pk is None else pk.hex(),
                   keygen=h.counts(), trace=tr, calls_at_each_search_address=extra//2+1)
        if mode == "exhausted":
            h = ref.Oracle(ScriptedSearch(mode))
            st = {}
            assert ref.sign("pilot", ZERO, ZERO, h, st) is None
            assert h.blocks == 392638+extra and set(h.phases) == {"tree.heap", "tree.search"}
            row.update(sign=h.counts(), sign_trace=st, signature=None)
        if mode == "repeat":
            # t=0,1 reuse exactly the same second input, not just the same address.
            [(duplicate, times)] = [(f, n) for f, n in backend.second_frames.items() if n > 1]
            assert times == 2 and sum(backend.second_frames.values()) == 3
            before = h.calls
            with h.phase("diagnostic.replay"):
                assert h(duplicate) == 1
            assert h.calls == before+1
            row.update(distinct_second_frames=len(backend.second_frames), repeated_frame=duplicate.hex(),
                       repeated_answer=(1).to_bytes(32, "little").hex(), uses_before_replay=times,
                       replay_calls=1, replay_blocks=1)
        cases[mode] = row
    return cases


def restoration_case(equal_modulus):  # Codec.lean:85-90; HMsgCode.lean:449-456; SPEC.md:29,61
    # Make the computed half x zero. Pick w2 so that the H_msg gate is exactly r.
    y = M if equal_modulus else T_MSG*257 + 181
    q, r = divmod(y, T_MSG)
    hmsg = (r*NM5 << 128).to_bytes(32, "little")
    def answer(frame):  # Wire.lean:248-257; all non-message answers zero
        return hmsg if frame[0] == 3 else ZERO
    p = replace(ref.decode(bytes(2832)), authTopRem=q)
    row = dict(x=0, r=r, difference=-r, q0=q & ~255, restored_q=q, candidate_y=y,
               hmsg_answer=hmsg.hex(), variants={})
    for v in ("accepted", "pilot"):
        raw, h, vt = ref.encode(p, v), ref.Oracle(answer), {}
        verdict = ref.verify(v, PK, ZERO, raw, h, vt)
        assert verdict == (not equal_modulus)
        assert h.blocks == ((1 if v == "accepted" else 2321) if equal_modulus else 2322)
        if verdict:
            assert vt["layers"][-1]["own_half"] == 0 and vt["layers"][-1]["path"][-1] == y
            assert vt["restored_top_quotient"] == q and ref.restore_top(q & ~255, 0, r) == y
        else:
            assert ref.restore_top(q & ~255, 0, r) is None
        row["variants"][v] = dict(signature=raw.hex(), verdict=verdict, counts=h.counts())
    return row


def invalid_cases():  # Codec.lean:369-373; FracCodec.lean:105-106; docs/SPEC.md:27,61
    cases = {}
    for v in ("accepted", "pilot"):
        wide = bytes(2658) + P.to_bytes(174, "little")
        raw = wide if v == "accepted" else compact(wide)
        lengths = [ref.SIZE[v]-1, ref.SIZE[v]+1]
        rows = {}
        for k, data in [("SMALL=P", raw)] + [(f"length-{n}", bytes(n)) for n in lengths]:
            h = ref.Oracle()
            assert ref.decode(data, v) is None and not ref.verify(v, PK, ZERO, data, h)
            assert h.calls == h.blocks == 0
            rows[k] = dict(length=len(data), verdict=False, counts=h.counts())
            if k == "SMALL=P":
                rows[k]["signature"] = data.hex()
            else:
                rows[k]["fill_byte"] = 0
        cases[v] = rows
    return cases


def memo_address_case(ly):  # Scheme.lean:636-659 (repeat a rejected address on message draw 2)
    # First draw selects all leaf indices zero. Force only its target WOTS site to fail.
    # Second draw changes a lower coordinate but repeats the excluded address.
    # Third draw changes the excluded coordinate: this signing attempt must run.
    bit = 10 if ly == 2 else 19  # HMsgCode.lean:402-405: w0 low bits for lf2/lf3
    def answer(frame):  # Wire.lean:248,260; no dependence on query history
        if frame[0] == 3:
            r = int.from_bytes(frame[8:24], "little")
            w0 = (1 if ly == 2 else 1 << 10) if r == 1 else (1 << bit if r == 2 else 0)
            return w0.to_bytes(32, "little")
        if frame[0] == 4:
            hdr = int.from_bytes(frame[:8], "little")
            if (hdr >> 8) & 15 == ly and (hdr >> 12) & 4095 == 0 and frame[8:16] == bytes(8):
                return bytes([255])*32
        return ZERO
    h, tr = ref.Oracle(answer), {}
    raw = ref.sign("pilot", ZERO, ZERO, h, tr)
    assert raw is not None and tr["t"] == 0 and tr["memo_skips"] == 1
    assert [(a["trial"], a["failed_layer"]) for a in tr["attempts"]] == [(0, ly), (2, None)]
    assert h.phases["sign.message"]["calls"] == 3 and h.phases["sign.bgs"]["blocks"] == 2*573470
    assert h.phases[f"sign.ht{ly}.grind"]["calls"] == ref.MAX_CTR[ly]+1
    hv = ref.Oracle(answer)
    assert ref.verify("pilot", PK, ZERO, raw, hv) and hv.blocks == 2322
    return dict(rejected_layer=ly, signature_sha256=hashlib.sha256(raw).hexdigest(),
                sign_trace=tr, verdict=True, sign=h.counts(), verify=hv.counts())


def codebooks():  # BgsCode.lean:35,170,286-288; WotsCode.lean:935,988,1000,1075
    for ri in (0, 1, 11):
        n = suffix_count(CAPS[ri], E[ri])
        words = [bgs_digits(ri, i) for i in range(n)]
        assert n == (248 if ri == 0 else 159 if ri == 11 else 275)
        assert all(a < b for a, b in zip(words, words[1:]))
        assert all(sum(w) == E[ri] and all(d <= c for d, c in zip(w, CAPS[ri])) for w in words)
    vectors = []
    for ly in (0, 2):
        n = sum(a*b for s in range(V[ly]+1) for c in (0, 1) for a, b in [split_counts(ly, s, c)])
        assert n == N[ly]
        for rank in (0, 1, n//3, n//2, n-1):
            ds = ref.unrank_wots(ly, rank)
            assert rank_wots(ly, ds) == rank
            assert len(ds) == ref.L[ly] and sum(ds) == V[ly] and ds.count(ref.W[ly]-2) <= 1
            vectors.append(dict(layer=ly, rank=rank, digits=ds))
    return vectors


def main():  # docs/SPEC.md:59-61
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true", help="replace fixtures; default compares")
    ap.add_argument("--out", default=VECTORS)
    a = ap.parse_args()
    start = perf_counter()
    fixture("codec", codec_vector(), a.write, a.out)
    fixture("scripted", dict(sk=ZERO.hex(), msg=ZERO.hex(), pk=PK.hex(),
            search=search_cases(), negative_x_minus_r=restoration_case(False),
            y_equal_modulus=restoration_case(True), invalid=invalid_cases(), wots_ranks=codebooks(),
            repeated_signing_addresses=[memo_address_case(ly) for ly in (2, 3)]), a.write, a.out)
    print(f"Codec, first/last/repeated rows, exhaustion, both restoration boundaries and rank checks: {perf_counter()-start:.3f}s")


if __name__ == "__main__":
    main()
