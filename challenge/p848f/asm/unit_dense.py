"""E5 (part): the dense decoder alone, in the real verify image, on synthetic answers, against dense_ref.py.

A driver appended to the verify code (test image only, never shipped) runs N vectors: each writes a sentinel over
[0x1500, 0x1600), puts a 32-byte answer in HOUT, sets a0 layer, a1 signer flag, a2 target, calls the decoder through
the old wots_eval_digest entry word (so the entry jump is included), and stores a0, a1, a2 and the 32 dwords of
[0x1500, 0x1600). Checked per vector: the verdict, the label, the L digits, a2 unchanged, nothing written outside
the L digits (nothing at all when invalid); per call (--measure at the entry, caller-saved mask t0..t6, a0, a1,
a3..a7): no other register changed. Vectors per layer: X = 0, 1, 2^64 (borrow), T C - 1, T C, T C + 1, 5 2^125 - 1;
both sides of every split boundary (r = H[k] - 1, H[k]) with random labels; the first and last rank; random words
over [0, 5 2^125); signer calls with the matching and a wrong target.

    python3 -B unit_dense.py [--work DIR] [--code PATH]     last line UNIT_DENSE PASSED (prints the cycle maxima)
"""
import argparse, json, random, subprocess
from pathlib import Path

import dense_ref as D
import rv

HERE = Path(__file__).resolve().parent
WORK = Path("/tmp/p848-asm")
VEC, OUT, STRIDE = 0x100000, 0x200000, 512
SENT = 0x5A5A5A5A5A5A5A5A
CLOB = (7 << 5) | (1 << 10) | (1 << 11) | (0x1F << 13) | (0xF << 28)     # t0-t2, a0, a1, a3-a7, t3-t6


class UnitFailure(Exception):
    pass


def driver(base, entry):
    a = rv.Asm(base)
    a("lui", "s0", VEC >> 12); a("ld", "s2", 0, "s0"); a("addi", "s0", "s0", 64); a("lui", "s1", OUT >> 12)
    a.label("loop"); a("beq", "s2", "zero", "done")
    a("lui", "t0", 1); a("addi", "t0", "t0", 1280); a("addi", "t1", "t0", 256); a("ld", "t2", 56, "s0")
    a.label("fill"); a("sd", "t2", 0, "t0"); a("addi", "t0", "t0", 8); a("bltu", "t0", "t1", "fill")
    a("lui", "t0", 1)
    for k in range(4):
        a("ld", "t1", 8 * k, "s0"); a("sd", "t1", 64 + 8 * k, "t0")
    a("ld", "a0", 32, "s0"); a("ld", "a1", 40, "s0"); a("ld", "a2", 48, "s0")
    a("jal", "ra", entry)
    a("sd", "a0", 0, "s1"); a("sd", "a1", 8, "s1"); a("sd", "a2", 16, "s1")
    a("lui", "t0", 1); a("addi", "t0", "t0", 1280); a("addi", "t1", "t0", 256); a("addi", "t3", "s1", 24)
    a.label("copy"); a("ld", "t2", 0, "t0"); a("sd", "t2", 0, "t3"); a("addi", "t0", "t0", 8); a("addi", "t3", "t3", 8)
    a("bltu", "t0", "t1", "copy")
    a("addi", "s0", "s0", 64); a("addi", "s1", "s1", STRIDE)
    a("addi", "s2", "s2", -1); a("jal", "zero", "loop")
    a.label("done"); a("addi", "t0", "zero", 1); a("addi", "a0", "zero", 0); a("ecall")
    return a.assemble()


def answer_for(rng, X):
    """32 answer bytes whose digest parse (K: w0, w1 mod 2^58, d at bit 58, d = ((w2 mod 35) + 16 (w3 mod 35)) mod 35)
    flattens to X (X < 35 * 2^122)."""
    lo, hi = X & ((1 << 64) - 1), X >> 64
    d, h58 = hi >> 58, hi & ((1 << 58) - 1)
    assert d < 35
    w1 = h58 | (rng.getrandbits(6) << 58)
    w3 = rng.getrandbits(64)
    w2 = rng.getrandbits(58)
    w2 += (d - (w2 % 35) - 16 * (w3 % 35)) % 35
    assert ((w2 % 35) + 16 * (w3 % 35)) % 35 == d
    return b"".join(x.to_bytes(8, "little") for x in (lo, w1, w2, w3))


def vectors(rng, n_random=150):
    out = []                                   # (layer, X, flag, target, kind)
    for l, sh in enumerate(D.LAYERS):
        T, C = sh.T, sh.C
        for X, kind in ((0, "X=0"), (1, "X=1"), (1 << 64, "X=2^64 (borrow)"), (T * C - 1, "X=TC-1"), (T * C, "X=TC"),
                        (T * C + 1, "X=TC+1"), ((35 << 122) - 1, "X=35*2^122-1"), ((1 << 64) + 1, "X=2^64+1")):
            out.append((l, X, 0, 0, kind))
        for r in D.boundary_ranks(sh):
            out.append((l, 1 + rng.randrange(T) + T * r, 0, 0, "boundary"))
        out.append((l, 1 + 0 + T * (C - 1), 0, 0, "last rank, label 0"))
        for _ in range(n_random):
            out.append((l, rng.randrange(35 << 122), 0, 0, "random word"))
            out.append((l, 1 + rng.randrange(T) + T * rng.randrange(C), 0, 0, "random valid"))
        for _ in range(20):                    # signer: matching target, wrong target, invalid word
            t, r = rng.randrange(T), rng.randrange(C)
            out.append((l, 1 + t + T * r, 1, t, "signer match"))
            out.append((l, 1 + t + T * r, 1, (t + 1 + rng.randrange(T - 1)) % T, "signer wrong target"))
            out.append((l, T * C + 1 + rng.randrange(1 << 64), 1, rng.randrange(T), "signer invalid"))
    # The high word ties at X = T*C; the last label is T-1. A wrong target then
    # reaches the longest rejection after the low-word comparison.
    out.extend((l, sh.T * sh.C, 1, 0, "signer mismatch on high-word tie")
               for l, sh in enumerate(D.LAYERS))
    return out


def run_unit(work=WORK, code=None, n_random=150, seed=2870, data=None, entry=None):
    exe = work / "f5run"
    code = Path(code) if code else HERE / "build/f5d_verify.code"
    data = Path(data) if data else HERE / "build/f5d_verify.data"
    lay = json.loads((HERE / "images/f5d_layout.json").read_text())
    words = [int.from_bytes(code.read_bytes()[i:i + 4], "little") for i in range(0, len(code.read_bytes()), 4)]
    labels = json.loads((HERE / "images/labels.json").read_text())["labels"]["verify"]
    entry = entry if entry is not None else labels["wots_eval_digest"]
    base = 0x1000 + 4 * len(words)
    drv = driver(base, entry)
    img = work / "unit.code"
    img.write_bytes(b"".join(w.to_bytes(4, "little") for w in words + drv))
    rng = random.Random(seed)
    vecs = vectors(rng, n_random)
    blob = len(vecs).to_bytes(8, "little") + bytes(56)
    for l, X, flag, t, _ in vecs:
        blob += answer_for(rng, X) + b"".join(v.to_bytes(8, "little") for v in (l, flag, t, SENT))
    (work / "unit.vec").write_bytes(blob)
    args = [exe, "bare", img, data, "-", "--pc", base, "--load", VEC, work / "unit.vec", "--dump", OUT,
            STRIDE * len(vecs), work / "unit.out", "--measure", entry, CLOB, work / "unit.meas", "--max-cycles", 100_000_000]
    p = subprocess.run([str(x) for x in args], capture_output=True, text=True)
    if p.returncode:
        raise UnitFailure(p.stderr)
    r = json.loads(p.stdout.strip().splitlines()[-1])
    if r["status"] != "halt" or r["exit"] != 0:
        raise UnitFailure(f"driver did not halt cleanly: {r}")
    outb = (work / "unit.out").read_bytes()
    meas = [tuple(map(int, x.split())) for x in (work / "unit.meas").read_text().splitlines()]
    if len(meas) != len(vecs):
        raise UnitFailure(f"{len(meas)} measured calls for {len(vecs)} vectors")
    stats = {l: dict(n=0, valid=0, max_valid=0, max_invalid=0, kinds=set()) for l in range(4)}
    for k, ((l, X, flag, t, kind), (cyc, steps, viol)) in enumerate(zip(vecs, meas)):
        o = outb[STRIDE * k:STRIDE * k + 24 + 256]
        g = [int.from_bytes(o[8 * i:8 * i + 8], "little") for i in range(35)]
        sh = D.LAYERS[l]
        lo, hi = X & ((1 << 64) - 1), X >> 64
        ok, lab, digs = D.decode(l, lo, hi)
        if flag and ok and lab != t:
            ok, lab, digs = False, 0, None
        want_a1 = lab if ok else 0
        where = f"layer {l} {kind} X={X} flag={flag}"
        if (g[0], g[1]) != (int(ok), want_a1):
            raise UnitFailure(f"{where}: a0, a1 = {g[0]}, {g[1]}; reference {int(ok)}, {want_a1}")
        if g[2] != t:
            raise UnitFailure(f"{where}: a2 changed")
        mem = g[3:35]
        if ok:
            if mem[:sh.L] != digs:
                raise UnitFailure(f"{where}: digits {mem[:sh.L]} != reference {digs}")
            if any(x != SENT for x in mem[sh.L:]):
                raise UnitFailure(f"{where}: wrote above the {sh.L} digits")
        elif any(x != SENT for x in mem):
            raise UnitFailure(f"{where}: wrote digits on an invalid word")
        if viol:
            raise UnitFailure(f"{where}: {viol} registers outside the clobber list changed")
        s = stats[l]
        s["n"] += 1
        s["kinds"].add(kind)
        if ok:
            s["valid"] += 1
            s["max_valid"] = max(s["max_valid"], cyc)
        else:
            s["max_invalid"] = max(s["max_invalid"], cyc)
    for s in stats.values():
        s["kinds"] = len(s["kinds"])
    return stats, len(vecs)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--work", default=str(WORK))
    ap.add_argument("--code", default=None)
    a = ap.parse_args()
    try:
        stats, n = run_unit(Path(a.work), a.code)
    except UnitFailure as e:
        print(f"UNIT_DENSE FAILED: {e}")
        raise SystemExit(1)
    for l, s in stats.items():
        print(f"layer {l}: {s['n']} vectors ({s['valid']} valid); cycles per call incl. entry jump and return: "
              f"valid max {s['max_valid']}, rejected max {s['max_invalid']}")
    print(f"{n} vectors agree with dense_ref.py")
    print("UNIT_DENSE PASSED")


if __name__ == "__main__":
    main()
