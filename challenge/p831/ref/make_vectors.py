#!/usr/bin/env python3
"""Regenerate (or compare) complete reference vectors. Timings are not part of fixtures."""
import argparse
from dataclasses import asdict, replace
import hashlib
from time import perf_counter

import ref
from fixtures import INPUTS, VECTORS, fixture


def full_vector(name, sk, msg, zero_oracle=False):  # Scheme.lean:518,695,779; docs/SPEC.md:59-61
    backend = (lambda _: bytes(32)) if zero_oracle else ref.wire.sha256_answer
    record = dict(oracle="constant-zero" if zero_oracle else "SHA-256", sk=sk.hex(),
                  message=msg.hex(), variants={})
    for variant in ("accepted", "pilot"):
        hk, hs, hv = [ref.Oracle(backend) for _ in range(3)]
        kt, st, vt = {}, {}, {}
        start = perf_counter()
        pk = ref.keygen(variant, sk, hk, kt)
        kdone = perf_counter()
        sig = ref.sign(variant, sk, msg, hs, st)
        sdone = perf_counter()
        assert pk is not None and sig is not None
        verdict = ref.verify(variant, pk, msg, sig, hv, vt)
        done = perf_counter()
        print(f"{name:14} {variant:8} keygen {kdone-start:.3f}s  sign {sdone-kdone:.3f}s  "
              f"verify {done-sdone:.4f}s  blocks {hk.blocks}/{hs.blocks}/{hv.blocks}", flush=True)
        assert verdict and len(sig) == ref.SIZE[variant] and (hv.calls, hv.blocks) == (2302, 2322)
        parsed = ref.decode(sig, variant)
        assert ref.encode(parsed, variant) == sig
        restored = replace(parsed, authTopRem=vt["restored_top_quotient"])
        assert restored.authTopRem == st["authTopRem"]
        signed_wide = (sig if variant == "accepted" else
                       sig[:2565] + bytes([st["authTopRem"] & 255]) + sig[2565:])
        assert ref.encode(restored) == signed_wide
        assert hashlib.sha256(signed_wide).hexdigest() == st["wide_sha256"]
        assert ref.encode(restored, variant) == sig
        assert kt["t"] == st["t"] and kt["halves"] == vt["layers"][-1]["ordered_pair"]
        assert hk.blocks == 392639 + 2*(kt["t"] or 0)
        # Cross-check phase accounting: independent of SHA's internal finalize/padding.
        for h in (hk, hs, hv):
            assert sum(v["calls"] for v in h.phases.values()) == h.calls
            assert sum(v["blocks"] for v in h.phases.values()) == h.blocks
        if zero_oracle:
            assert pk == bytes(16) and sig == bytes(ref.SIZE[variant])
            assert (hk.blocks, hs.blocks, hv.blocks) == (392639, 3415137, 2322)
        elif name == "zero" and variant == "pilot":
            assert kt["t"] == 416 and pk.hex() == "5f23898342d62d291e24b12435a9d48e"
        record["variants"][variant] = dict(public_key=pk.hex(), t=kt["t"], signature=sig.hex(),
            decoded=asdict(parsed), verdict=verdict, keygen=kt, sign=st, verify=vt,
            counts=dict(keygen=hk.counts(), sign=hs.counts(), verify=hv.counts()))
    return record


def main():  # docs/SPEC.md:59-61
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--case", choices=[*INPUTS, "constant-zero", "all"], default="all")
    ap.add_argument("--write", action="store_true", help="replace fixtures; default compares")
    ap.add_argument("--out", default=VECTORS)
    a = ap.parse_args()
    for name in [*INPUTS, "constant-zero"]:
        if a.case not in ("all", name):
            continue
        z = name == "constant-zero"
        v = full_vector(name, *INPUTS["zero" if z else name], z)
        fixture(name if z else "sha256-"+name, v, a.write, a.out)


if __name__ == "__main__":
    main()
