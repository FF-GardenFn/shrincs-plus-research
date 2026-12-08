#!/usr/bin/env python3
"""Compare independent trees, then encode, restore and verify all 416 pilot openings."""
import argparse
from collections import Counter
from dataclasses import asdict, replace
import hashlib
import json
from pathlib import Path
from time import perf_counter

import ref
from codec import compact, expand
from codes import LIVE
from fixtures import INPUTS, VECTORS, fixture
from trees import freeze, ordered, public_root, join

SAMPLE_KEYS = {name: sk for name, (sk, _) in INPUTS.items()}
SAMPLE_KEYS.update({f"sample-{i}": hashlib.sha256(f"p831 top sample {i}".encode()).digest()
                    for i in range(3, 8)})
BOUNDARIES = {0, 255, 256, 383, 384, 415}


def heap_first_hit(h, levels):  # docs/SPEC.md:21; Scheme.lean:491-496
    """Independent search check: follow heap indices from [448,512) to its half."""
    k0, index = 6, 448 >> 6
    left, ordinary_right = levels[-1]
    if left % 256 == ordinary_right % 256:
        return 0, levels[k0][index], levels[k0+1][index//2], ordinary_right
    for t in range(1, 32768):
        idx = index
        path = [levels[k0][idx] ^ t]
        for k in range(k0, len(levels)-1):
            pair = ordered(idx, path[-1], levels[k][idx ^ 1])
            idx //= 2
            path.append(join(h, 3, 0, k, idx, *pair))
        if path[-1] % 256 == left % 256:
            return (t, *path)
    raise AssertionError("no winner for test key")


def check_top(sk, dump=None):  # Scheme.lean:465-519,526-554; docs/SPEC.md:21,27,29,59
    hs = [ref.Oracle(), ref.Oracle()]
    a, b = [ref.tree(3, 0, sk, "accepted", h, order) for h, order in zip(hs, ("heap", "stream"))]
    chk = ref.Oracle()
    assert a.halves == b.halves and a.spine == b.spine
    base_pair = a.halves
    accepted_pk = public_root(chk, a.halves)
    for lf in range(416):
        path = a.opening(lf)
        assert a.leaf(lf) == b.leaf(lf) and path == b.opening(lf)
        x = ref.climb(chk, 3, 0, lf, a.leaf(lf), path[:-1])
        pair = ordered(lf >> 8, x, path[-1])
        assert pair == base_pair and public_root(chk, pair) == accepted_pk
    expected = heap_first_hit(chk, a.levels)
    for h, built in zip(hs, (a, b)):
        with h.phase("tree.search"):
            freeze(h, built)
    assert a.winner == b.winner and a.halves == b.halves
    assert (a.winner.t, a.winner.d, a.winner.middle, a.winner.right) == expected
    assert all(h.calls == 390078+2*a.winner.t and h.blocks == 392638+2*a.winner.t for h in hs)
    pk = public_root(chk, a.halves)
    samples, digest = [], hashlib.sha256()
    for lf in range(416):
        leaf, path = b.leaf(lf), b.opening(lf)
        assert leaf == a.leaf(lf) and path == a.opening(lf)
        q, r = divmod(path[8], ref.T_MSG)
        aq, ac = divmod(path[0], ref.T[3])
        # All other fields are zero in this opening-only fixture, not a full FTS signature.
        p = ref.ParsedSig(0, [0]*4, q, [0, 0, 0, aq], [0]*5, [0]*129, [0]*30+path[1:8])
        wide = ref.encode(p)
        packed = compact(wide)
        dec = ref.decode(packed, "pilot")
        assert dec == replace(p, authTopRem=q & ~255)
        assert ref.encode(dec, "accepted") == expand(packed)
        auth0 = ref.reconstruct(dec.auth0Rem[3], ac, ref.T[3])
        x = ref.climb(chk, 3, 0, lf, leaf, [auth0]+dec.merkle[30:37])
        y = ref.restore_top(dec.authTopRem, x, r)
        assert y == path[-1] and x % 256 == y % 256
        pair = ordered(lf >> 8, x, y)
        assert pair == a.halves and public_root(chk, pair) == pk
        restored = replace(dec, authTopRem=y // ref.T_MSG)
        assert ref.encode(restored) == wide and ref.encode(restored, "pilot") == packed
        for label in [leaf]+path:
            digest.update(label.to_bytes(16, "little"))
        item = dict(leaf_index=lf, leaf_node=leaf, path=path, auth0_residue=ac,
                    x=x, r=r, q0=dec.authTopRem, q=y // ref.T_MSG)
        if lf in BOUNDARIES:
            samples.append(item)
        if dump is not None:
            dump.write(json.dumps(dict(sk=sk.hex(), **item))+"\n")
    return dict(sk=sk.hex(), live_left=256, live_right=160, accepted_pk=accepted_pk.hex(),
                pilot_pk=pk.hex(), accepted_halves=base_pair, pilot_halves=a.halves,
                ordinary_spine={f"{k},{i}": v for (k, i), v in a.spine.items()},
                winner=asdict(a.winner), all_pilot_openings_sha256=digest.hexdigest(),
                sample_openings=samples, build_counts={o: h.counts() for o, h in zip(("heap", "stream"), hs)})


def check_lower_signed():  # Scheme.lean:526-554,567-594; docs/SPEC.md:59
    """Compare every live opening at every lower tree address used by the full SHA fixtures."""
    count = 0
    for name, (sk, _) in INPUTS.items():
        vs = json.loads((VECTORS / ("sha256-"+name+".json")).read_text())["variants"]
        trees = {}
        for v in vs.values():
            for attempt in v["sign"]["attempts"]:
                stop = attempt["failed_layer"]
                for ly in range(3 if stop is None else min(3, stop)):
                    tr = attempt["pos"] >> (ref.OFFSET[ly]+ref.H[ly])
                    trees.setdefault((ly, tr), [])
            for row in v["verify"]["layers"][:3]:
                trees[row["layer"], row["address"]].append(row)
        for (ly, addr), rows in trees.items():
            a = ref.tree(ly, addr, sk)
            b = ref.tree(ly, addr, sk, order="stream")
            chk, k = ref.Oracle(), ref.H[ly]-1
            assert a.halves == b.halves
            root = join(chk, ly, addr, k, 0, *a.halves)  # diagnostic only; signer uses the pair
            for lf in range(LIVE[ly]):
                path = b.opening(lf)
                assert path == a.opening(lf) and b.leaf(lf) == a.leaf(lf)
                x = ref.climb(chk, ly, addr, lf, b.leaf(lf), path[:-1])
                pair = ordered(lf >> k, x, path[-1])
                assert pair == a.halves and join(chk, ly, addr, k, 0, *pair) == root
                count += 1
            for row in rows:
                assert row["path"] == a.opening(row["leaf"]) and row["leaf_node"] == a.leaf(row["leaf"])
    return count


def main():  # docs/SPEC.md:59, exhaustive opening gate
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--key", type=bytes.fromhex, help="check just this 32-byte key")
    ap.add_argument("--dump-openings", type=Path, help="write one JSON line per pilot opening")
    ap.add_argument("--all-layers", action="store_true", help="also check lower trees in the SHA fixtures")
    ap.add_argument("--write", action="store_true", help="replace top.json; default compares it")
    a = ap.parse_args()
    if a.key is not None and a.write:
        ap.error("--write is for the fixed keys")
    start, rows = perf_counter(), {}
    sink = a.dump_openings.open("w", encoding="ascii") if a.dump_openings else None
    try:
        for name, sk in ({"custom": a.key} if a.key is not None else SAMPLE_KEYS).items():
            then = perf_counter()
            rows[name] = check_top(sk, sink)
            print(f"{name}: t={rows[name]['winner']['t']}, 256 left + 160 right, {perf_counter()-then:.3f}s", flush=True)
    finally:
        if sink is not None:
            sink.close()
    ts = Counter(v["winner"]["t"] for v in rows.values())
    print("First-hit t : number of keys =", dict(sorted(ts.items())), flush=True)
    if a.key is None:
        assert rows["zero"]["winner"]["t"] == 416
        assert rows["zero"]["pilot_pk"] == "5f23898342d62d291e24b12435a9d48e"
        fixture("top", dict(keys=rows, histogram={str(k): n for k, n in sorted(ts.items())}), a.write)
    print(f"Top gate: {perf_counter()-start:.3f}s", flush=True)
    if a.all_layers:
        start = perf_counter()
        n = check_lower_signed()
        print(f"Lower gates: {n} live openings, {perf_counter()-start:.3f}s")


if __name__ == "__main__":
    main()
