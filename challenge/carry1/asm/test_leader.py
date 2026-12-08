"""Carry1: the leader's OWN key generation, signing and verification in the test interpreter (run build.py first).

    python3 -B test_leader.py [--work DIR] [--keys N] [--msgs M]      (stage 1; images/leader_*)

Proves the harness is faithful to the base (the accepted 2,881-byte leader, #418) before anything is changed.
Compiles c1run.c into DIR (default: ./work/carry1-asm/), then for each key k (sk = SHA-256("carry1
test key k")) and message j (SHA-256("carry1 test message k/j")): keygen halts 0 with its blocks within the
keygen budget; sign halts 0 and writes 2,881 bytes; verify on (pk, msg, sig) halts 0 within 2,360 blocks (the
leader's proved count; the rule's bound is floor(4121 * 2881 / 5024) = 2,363) and 576,200 cycles (C); negatives
(single-bit flips at sampled positions, a flipped message bit, a flipped public-key bit) are rejected, and their
blocks and cycles are within the same bounds. One honest run of each program also logs every byte it writes
(--wlog), summarized as the leader's RAM map, and the first sign and verify also log which routines read each
HT_PARAMS field (--rwatch): +32..+56 only decode_wots, +112 nobody. Prints a JSON report; last line ALL LEADER
TESTS PASSED.
"""
from pathlib import Path
import argparse, hashlib, json, subprocess, sys, time

HERE = Path(__file__).resolve().parent
IMG = HERE / "images"
WORK_DEFAULT = Path("./work/carry1-asm")
S = 2881
VERIFY_PROVED_BLOCKS = 2360            # the leader's count (b3-machine.md; G/M/VerifyProof.lean)
VERIFY_RULE_BLOCKS = 4121 * S // 5024  # 2,363
C = 576200                             # claim.json
BUDGET_KEYGEN = 395263


def compile_runner(work):
    work.mkdir(parents=True, exist_ok=True)
    subprocess.run(["clang", "-O2", "-Wall", "-o", str(work / "c1run"), str(HERE / "c1run.c")], check=True)
    return work / "c1run"


def run(work, mode, img, inp, *opts):
    p = subprocess.run([str(work / "c1run"), mode, str(img) + ".code", str(img) + ".data", str(inp), *map(str, opts)],
                       capture_output=True, text=True)
    if p.returncode:
        raise SystemExit(f"c1run failed: {p.stderr}")
    return json.loads(p.stdout.strip().splitlines()[-1])


def ranges(path, gap=0x400):
    """Merged written ranges (hex lo, hi) of a --wlog file, gaps below `gap` closed."""
    rs = [tuple(int(t, 16) for t in line.split()) for line in Path(path).read_text().splitlines() if line.strip()]
    out = []
    for lo, hi in rs:
        if out and lo - out[-1][1] < gap:
            out[-1][1] = max(out[-1][1], hi)
        else:
            out.append([lo, hi])
    return [f"[{lo:#x}, {hi:#x})" for lo, hi in out]


def ht_readers(path, prefix):
    """Routines (by the leader's labels) whose loads read each HT_PARAMS field offset (mod 128) on this run."""
    import leanwords as L
    rr = L.routine_ranges(prefix)
    def routine(pc):
        i = (pc - 0x1000) // 4
        hits = [k for k, (a, n) in rr.items() if a <= i < a + n]
        return hits[0] if len(hits) == 1 else f"word {i} ({'/'.join(hits) or 'no routine'})"
    out = {}
    for line in Path(path).read_text().splitlines():
        pc, a = (int(t, 16) for t in line.split())
        off = (a - 0x2C00) % 128 // 8 * 8
        out.setdefault(f"+{off}", set()).add(routine(pc))
    return {k: sorted(v) for k, v in sorted(out.items(), key=lambda kv: int(kv[0][1:]))}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--work", default=str(WORK_DEFAULT))
    ap.add_argument("--keys", type=int, default=2)
    ap.add_argument("--msgs", type=int, default=2)
    args = ap.parse_args()
    work = Path(args.work)
    t0 = time.time()
    compile_runner(work)
    rep = dict(keys=[], negatives=0, negatives_rejected=0, verify_runs=0)
    vmax_b = vmax_c = 0
    for k in range(args.keys):
        sk = hashlib.sha256(b"carry1 test key %d" % k).digest()
        (work / "sk").write_bytes(sk)
        wl = ["--wlog", 0, 0x1000000, work / "kg.wlog"] if k == 0 else []
        kg = run(work, "keygen", IMG / "leader_keygen", work / "sk", "--out", work / "pk", 16, *wl)
        assert kg["status"] == "halt" and kg["exit"] == 0, kg
        assert kg["compressions"] <= BUDGET_KEYGEN, kg
        pk = (work / "pk").read_bytes()
        krec = dict(sk=sk.hex(), pk=pk.hex(), keygen_blocks=kg["compressions"], keygen_cycles=kg["cycles"], messages=[])
        if k == 0:
            rep["ram_keygen"] = ranges(work / "kg.wlog")
        for j in range(args.msgs):
            msg = hashlib.sha256(b"carry1 test message %d/%d" % (k, j)).digest()
            (work / "skmsg").write_bytes(sk + msg)
            wl = ["--wlog", 0, 0x1000000, work / "sg.wlog"] if (k, j) == (0, 0) else []
            sg = run(work, "sign", IMG / "leader_sign", work / "skmsg", "--out", work / "sig", S, *wl)
            assert sg["status"] == "halt" and sg["exit"] == 0, sg
            sig = (work / "sig").read_bytes()
            assert len(sig) == S
            if (k, j) == (0, 0):
                rep["ram_sign"] = ranges(work / "sg.wlog")
            (work / "vin").write_bytes(pk + msg + sig)
            if (k, j) == (0, 0):   # which code reads HT_PARAMS (the group's fields +32..+56, +112)
                rep["ht_params_readers"] = {}
                for mode, img, inp, extra in (("sign", "sign", work / "skmsg", []), ("verify", "verify", work / "vin", ["--sig-bytes", S])):
                    run(work, mode, IMG / ("leader_" + img), inp, *extra, "--rwatch", 0x2C00, 0x2E00, work / f"{mode}.rw")
                    rep["ht_params_readers"][mode] = ht_readers(work / f"{mode}.rw", "SG" if mode == "sign" else "VR")
            wl = ["--wlog", 0, 0x1000000, work / "vf.wlog"] if (k, j) == (0, 0) else []
            v = run(work, "verify", IMG / "leader_verify", work / "vin", "--sig-bytes", S, *wl)
            assert v["status"] == "halt" and v["exit"] == 0, ("the leader's verifier rejected its own signature", v)
            if (k, j) == (0, 0):
                rep["ram_verify"] = ranges(work / "vf.wlog")
            rep["verify_runs"] += 1
            vmax_b, vmax_c = max(vmax_b, v["compressions"]), max(vmax_c, v["cycles"])
            negs = []
            for pos in sorted({0, 1, 7, 100, 147, 148, 1000, 1500, 2000, 2500, 2875, 2879, 2880} | {(37 * j + 11 * k + 5) % S}):
                for bit in (0, 7):
                    b = bytearray(sig)
                    b[pos] ^= 1 << bit
                    negs.append(("flip", pos, bit, pk + msg + bytes(b)))
            negs.append(("msg", 0, 0, pk + bytes([msg[0] ^ 1]) + msg[1:] + sig))
            negs.append(("pk", 0, 0, bytes([pk[0] ^ 1]) + pk[1:] + msg + sig))
            accepted = []
            for kind, pos, bit, n in negs:
                (work / "vneg").write_bytes(n)
                r = run(work, "verify", IMG / "leader_verify", work / "vneg", "--sig-bytes", S)
                rep["negatives"] += 1
                rep["verify_runs"] += 1
                if r["status"] == "halt" and r["exit"] == 0:
                    accepted.append((kind, pos, bit))
                else:
                    rep["negatives_rejected"] += 1
                vmax_b, vmax_c = max(vmax_b, r["compressions"]), max(vmax_c, r["cycles"])
            krec["messages"].append(dict(msg=msg.hex(), sign_blocks=sg["compressions"], sign_cycles=sg["cycles"],
                                         verify_blocks=v["compressions"], verify_cycles=v["cycles"],
                                         sig_sha256=hashlib.sha256(sig).hexdigest()[:16], negatives_accepted=accepted))
        rep["keys"].append(krec)
    rep["verify_max_blocks"] = vmax_b
    rep["verify_max_cycles"] = vmax_c
    rep["seconds"] = round(time.time() - t0, 1)
    print(json.dumps(rep, indent=1))
    for kr in rep["keys"]:
        for m in kr["messages"]:
            print(f"key {kr['pk'][:8]} msg {m['msg'][:8]}: keygen {kr['keygen_blocks']} blocks, sign {m['sign_blocks']} "
                  f"blocks / {m['sign_cycles']} cycles, verify {m['verify_blocks']} blocks / {m['verify_cycles']} cycles")
    assert vmax_b <= VERIFY_PROVED_BLOCKS <= VERIFY_RULE_BLOCKS and vmax_c <= C, (vmax_b, vmax_c)
    assert rep["negatives_rejected"] == rep["negatives"], "a corrupted signature was accepted"
    for mode, rd in rep["ht_params_readers"].items():   # the group's fields: today only decode_wots reads +32..+56
        assert all(set(rd.get(o, [])) <= {"decode_wots"} for o in ("+32", "+40", "+48", "+56")), (mode, rd)
        assert "+112" not in rd, (mode, rd)
    print(f"verify runs {rep['verify_runs']}: max {vmax_b} blocks (<= {VERIFY_PROVED_BLOCKS}), max {vmax_c} cycles "
          f"(<= {C}); {rep['negatives_rejected']}/{rep['negatives']} negatives rejected; {rep['seconds']} s")
    print("ALL LEADER TESTS PASSED")


if __name__ == "__main__":
    main()
