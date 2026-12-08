"""Emulation tests of the Tail7 images (run build.py first). Tail8 port: parent #403, S = 2,887 -> 2,886.

    python3 -B test.py [--work DIR] [--keys N] [--msgs M]

Compiles t7run.c into DIR (default: a fresh temporary directory), then for each key:
  1. keygen7: pk, exit 0, blocks; the cache before the search is dumped and the search is replayed in Python
     (`matchLoop` with hashlib.sha256 as H): winning counter, the three written slots and the public key must
     agree with the machine byte for byte, and the machine's HASH inputs inside match_search must be the
     Python frames in order.
  2. for each message: sign7 (2,887 bytes written; the first 2,886 are the signature), the searched cache in
     the signer equals keygen's; verify7 on (pk, msg, sig[:2886]) accepts; the parent's verifier accepts the
     signer's full 2,887 bytes under the new pk; single-bit flips at sampled positions of the 2,886 bytes,
     a wrong message and a wrong key are rejected by verify7; verify7's ordered query transcript (sha256 over
     (len, bytes) of every HASH input) equals the parent verifier's on the 2,887 bytes.
  0. first, the parent's own images (keygen, sign, verify at S = 2,887) run and accept in the emulator.
  3. register and memory contracts at the call sites (t7run --poison, a dynamic read-before-write check on every
     honest run): the signer's code from 0x10b4 on reads none of ra, t0-t6, a0-a7, [0x1000,0x10c0), [0x1200,0x1220)
     before writing them (what sign_tramp and match_search change against the parent); the verifier's code from the
     return after layer 3 (fourth arrival at 0x1584) reads none of ra, t0-t6, a0-a7, s3, HBUF [0x1000,0x1040); every
     entry of ht_ver_tree (reached from verify_tail with t0 = 3) reads t0 only after writing it; K1 from its entry
     reads, of the registers it did not write, only s2 (the tree word, 0 in the initial state) and s6-s9 (spilled to
     the stack by ht_build_tree and restored), and no byte of [0x1000,0x3000) it did not write.
Reports blocks and cycles of every verify7 run (maxima against 2,367 and 577,200) and trial counts.
"""
from pathlib import Path
import argparse, hashlib, json, os, struct, subprocess, sys, tempfile
import leanwords as L

HERE = Path(__file__).resolve().parent
IMG = HERE / "images"
CAP = 28672
REGS_CLOBBERED = (1 << 1) | (7 << 5) | (0xFF << 10) | (0xF << 28)   # ra, t0-t2, a0-a7, t3-t6
S3 = 1 << 19
S_PARENT, S7 = 2887, 2886
VERIFY_MAX_BLOCKS, C7 = 2367, 577200     # floor(4121 * 2886 / 5024) = 2367; C of the 2,886-byte candidate


def run(work, mode, img, inp, *opts):
    p = subprocess.run([str(work / "t7run"), mode, str(img) + ".code", str(img) + ".data", str(inp), *map(str, opts)],
                       capture_output=True, text=True)
    if p.returncode:
        raise SystemExit(f"t7run failed: {p.stderr}")
    return json.loads(p.stdout.strip().splitlines()[-1])


# ---- Python model of the search (Tail7/Scheme.lean `matchLoop`, `setSpine`, `keygenIdeal7`) -------
def slot_off(h, i):
    return 32 * (2 ** (9 - h) + i)


def slot(c, h, i):
    return struct.unpack_from("<QQQ", c, slot_off(h, i))


def red(ans):  # merkleNodeOf (#403): lo = ans[0..119], plus (ans[128..191] % 130) << 120; < 2^128, so hi = 0
    w0, w1, w2, _ = struct.unpack("<QQQQ", ans)
    return (w0, (w1 & ((1 << 56) - 1)) | ((w2 % 130) << 56), 0)


def hdr(i, h, himask=0):
    return (2 << 8) | (3 << 12) | ((i % 4096) << 16) | ((h % 32) << 28) | (himask << 40)


def wireH(tree, i, h, Lf, R):
    return struct.pack("<8Q", hdr(i, h, Lf[2] | (R[2] << 1)), tree, Lf[0], Lf[1], R[0], R[1], 0, 0)


def f7(x):  # node bits 88..95 = lo1 bits 24..31
    return (x[1] >> 24) & 255


def model_search(cache):
    kl, kr, s6, s7, xL = slot(cache, 5, 14), slot(cache, 5, 15), slot(cache, 6, 6), slot(cache, 7, 2), slot(cache, 8, 0)
    frames = []
    for c in range(CAP):
        F1 = wireH(c, 7, 5, kl, kr); a = hashlib.sha256(F1).digest()
        F2 = wireH(0, 3, 6, s6, red(a)); b = hashlib.sha256(F2).digest()
        F3 = wireH(0, 1, 7, s7, red(b)); y = hashlib.sha256(F3).digest()
        frames += [F1, F2, F3]
        if f7(red(y)) == f7(xL):
            root = hashlib.sha256(wireH(0, 0, 8, xL, red(y))).digest()
            return dict(c=c, p=red(a), q=red(b), xR=red(y), pk=root[:16], frames=frames)
    return dict(c=None, frames=frames)


def cap_test(work, kl_, sl_, keys, build_blocks):
    """The failure exits: copies of the keygen and sign images with the cap lowered to 1 (match_search word 37,
    `lui a4, 7`, replaced by `addi a4, zero, 1`), on a key whose trial 0 misses. Both must halt with exit 1 after
    exactly one trial (keygen build + 3 blocks, sign 1 + build + 3)."""
    import rv
    k = next(r for r in keys if r["trials"] > 1)
    sk = bytes.fromhex(k["sk"])
    (work / "sk").write_bytes(sk)
    (work / "skmsg").write_bytes(sk + bytes(32))
    out = {}
    for mode, labels in (("keygen", kl_), ("sign", sl_)):
        code = bytearray((IMG / f"{mode}.code").read_bytes())
        off = labels["match_search"] - 0x1000 + 4 * 37
        assert int.from_bytes(code[off:off + 4], "little") == rv.enc_u(7, rv.REG["a4"])
        code[off:off + 4] = rv.enc_i(1, 0, 0, rv.REG["a4"], 0x13).to_bytes(4, "little")
        (work / f"cap1_{mode}.code").write_bytes(bytes(code))
        (work / f"cap1_{mode}.data").write_bytes((IMG / f"{mode}.data").read_bytes())
        r = run(work, mode, work / f"cap1_{mode}", work / ("sk" if mode == "keygen" else "skmsg"))
        assert r["status"] == "halt" and r["exit"] == 1, (mode, r)
        assert r["compressions"] == (build_blocks + 3 if mode == "keygen" else 1 + build_blocks + 3), (mode, r)
        out[mode] = dict(exit=r["exit"], blocks=r["compressions"])
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--work")
    ap.add_argument("--keys", type=int, default=2)
    ap.add_argument("--msgs", type=int, default=3)
    args = ap.parse_args()
    work = Path(args.work) if args.work else Path(tempfile.mkdtemp(prefix="t7test-"))
    work.mkdir(parents=True, exist_ok=True)
    subprocess.run(["clang", "-O2", "-o", str(work / "t7run"), str(HERE / "t7run.c")], check=True)
    lay = json.loads((IMG / "layout.json").read_text())
    kl_ = {k: int(v, 16) for k, v in lay["keygen"]["labels"].items()}
    sl_ = {k: int(v, 16) for k, v in lay["sign"]["labels"].items()}
    ms_k, ms_s = kl_["match_search"], sl_["match_search"]
    ms_len = 4 * lay["fragments"]["match_search"]
    # the parent's verifier, for the 2,887-byte cross-check
    PL = L.parent_lists()
    par = work / "parent_verify"
    L.write_image(PL["verifyCode"], L.gamma_data(), par)
    L.write_image(PL["keygenCode"], b"", work / "parent_keygen")
    L.write_image(PL["signCode"], L.gamma_data(), work / "parent_sign")

    report = dict(keys=[], verify_runs=[], negatives=0, negatives_rejected=0)
    # 0. the parent's own images in this emulator
    sk = hashlib.sha256(b"tail7 test key 0").digest()
    msg = hashlib.sha256(b"tail7 test message 0/0").digest()
    (work / "sk").write_bytes(sk)
    (work / "skmsg").write_bytes(sk + msg)
    pkg = run(work, "keygen", work / "parent_keygen", work / "sk", "--out", work / "ppk", 16)
    psg = run(work, "sign", work / "parent_sign", work / "skmsg", "--out", work / "psig", S_PARENT)
    (work / "pvin").write_bytes((work / "ppk").read_bytes() + msg + (work / "psig").read_bytes())
    pvf = run(work, "verify", par, work / "pvin", "--sig-bytes", S_PARENT)
    assert pkg["exit"] == 0 and psg["exit"] == 0 and pvf["status"] == "halt" and pvf["exit"] == 0, (pkg, psg, pvf)
    report["parent_selfcheck"] = dict(keygen_blocks=pkg["compressions"], sign_blocks=psg["compressions"],
                                      verify_blocks=pvf["compressions"], verify_cycles=pvf["cycles"])
    vmax_blocks = vmax_cycles = 0
    for k in range(args.keys):
        sk = hashlib.sha256(b"tail7 test key %d" % k).digest()
        (work / "sk").write_bytes(sk)
        # keygen: the cache before the search (stop at glue word 10, the call of match_search)
        kpre = run(work, "keygen", IMG / "keygen", work / "sk", "--stop-pc", hex(kl_["keygen_glue"] + 40),
                   "--dump", "0x80000", "0x8000", work / "pre.bin")
        assert kpre["status"] == "stop"
        build_blocks = kpre["compressions"]
        report.setdefault("keygen_build_blocks", build_blocks)
        assert build_blocks == report["keygen_build_blocks"]
        pre = (work / "pre.bin").read_bytes()
        kg = run(work, "keygen", IMG / "keygen", work / "sk", "--out", work / "pk", 16,
                 "--dump", "0x80000", "0x8000", work / "post.bin", "--log-hash", hex(ms_k), hex(ms_k + ms_len), work / "kg.hlog",
                 "--poison", hex(kl_["keygen_glue"]), 1, hex(0xFFFFFFFA), "0x1000", "0x3000")
        assert kg["status"] == "halt" and kg["exit"] == 0, kg
        bt = kl_["ht_build_tree"]
        assert kg["poison_first"].split() == [f"{bt + 8:#x}:x22", f"{bt + 12:#x}:x23", f"{bt + 16:#x}:x24",
                                              f"{bt + 20:#x}:x25", f"{bt + 0x78:#x}:x18"], kg["poison_first"]
        report["keygen_initial_reads"] = kg["poison_first"]
        pk = (work / "pk").read_bytes()
        post = (work / "post.bin").read_bytes()
        M = model_search(pre)
        assert M["c"] is not None
        assert pk == M["pk"], "public key differs from the Python model"
        assert slot(post, 6, 7) == M["p"] and slot(post, 7, 3) == M["q"] and slot(post, 8, 1) == M["xR"]
        changed = [o for o in range(0, 0x8000, 8) if pre[o:o + 8] != post[o:o + 8]]
        allowed = {slot_off(6, 7), slot_off(6, 7) + 8, slot_off(7, 3), slot_off(7, 3) + 8, slot_off(8, 1), slot_off(8, 1) + 8}
        assert set(changed) <= allowed, [hex(o) for o in changed]
        logged = [bytes.fromhex(l.split()[2]) for l in (work / "kg.hlog").read_text().splitlines()]
        assert logged == M["frames"], "match_search HASH inputs differ from the model frames"
        # c = 0 reproduces the parent's three nodes
        assert hashlib.sha256(M["frames"][0]).digest() and red(hashlib.sha256(M["frames"][0]).digest()) == slot(pre, 6, 7)
        assert red(hashlib.sha256(M["frames"][1]).digest()) == slot(pre, 7, 3)
        assert red(hashlib.sha256(M["frames"][2]).digest()) == slot(pre, 8, 1)
        assert kg["compressions"] == build_blocks + 3 * (M["c"] + 1) + 1, kg["compressions"]
        krec = dict(sk=sk.hex(), pk=pk.hex(), trials=M["c"] + 1, keygen_blocks=kg["compressions"],
                    keygen_cycles=kg["cycles"], keygen_steps=kg["steps"], messages=[])
        for j in range(args.msgs):
            msg = hashlib.sha256(b"tail7 test message %d/%d" % (k, j)).digest()
            (work / "skmsg").write_bytes(sk + msg)
            sg = run(work, "sign", IMG / "sign", work / "skmsg", "--out", work / "sig", S_PARENT,
                     "--log-hash", hex(ms_s), hex(ms_s + ms_len), work / "sg.hlog",
                     "--poison", "0x10b4", 1, hex(REGS_CLOBBERED), "0x1000", "0x10c0", "--poison", "0x10b4", 1, 0, "0x1200", "0x1220")
            assert sg["status"] == "halt" and sg["exit"] == 0, sg
            assert sg["poison_violations"] == 0, ("signer's continuation reads what the search changed", sg)
            # the signer's searched cache equals keygen's
            run(work, "sign", IMG / "sign", work / "skmsg", "--stop-pc", "0x10b4", "--dump", "0x80000", "0x8000", work / "spost.bin")
            sp = (work / "spost.bin").read_bytes()
            assert all(slot(sp, h, i)[:2] == slot(post, h, i)[:2] for h in range(1, 9) for i in range(2 ** (9 - h))), \
                "signer's searched cache differs from keygen's"
            strials = len((work / "sg.hlog").read_text().splitlines()) // 3
            assert strials == M["c"] + 1
            sig = (work / "sig").read_bytes()
            sig7 = sig[:S7]
            (work / "vin").write_bytes(pk + msg + sig7)
            v = run(work, "verify", IMG / "verify", work / "vin", "--sig-bytes", S7,
                    "--poison", "0x1584", 4, hex(REGS_CLOBBERED | S3), "0x1000", "0x1040", "--poison", "0x22fc", 0, hex(1 << 5), 0, 0)
            assert v["status"] == "halt" and v["exit"] == 0, ("verify7 rejected", v)
            assert v["poison_violations"] == 0, ("verifier's continuation reads what the tail changed", v)
            report["contract_checks"] = report.get("contract_checks", 0) + 2
            report["verify_runs"].append(dict(blocks=v["compressions"], cycles=v["cycles"]))
            vmax_blocks, vmax_cycles = max(vmax_blocks, v["compressions"]), max(vmax_cycles, v["cycles"])
            # the parent's verifier on the full 2,887 bytes and the new public key
            (work / "vin8").write_bytes(pk + msg + sig)
            pv = run(work, "verify", par, work / "vin8", "--sig-bytes", S_PARENT)
            assert pv["status"] == "halt" and pv["exit"] == 0, ("parent verify rejected the 2,887-byte signature", pv)
            # same oracle transcript: verify7 on the 2,886 bytes issues exactly the parent's queries on the 2,887
            assert v["query_sha256"] == pv["query_sha256"] and v["compressions"] == pv["compressions"], (v, pv)
            # negatives
            negs = []
            for pos in sorted({0, 1, 7, 100, 1000, 1500, 2000, 2500, 2880, 2883, 2884, 2885} | {(37 * j + 11 * k + 5) % S7}):
                for bit in (0, 5):
                    b = bytearray(sig7); b[pos] ^= 1 << bit
                    negs.append(pk + msg + bytes(b))
            negs.append(pk + bytes([msg[0] ^ 1]) + msg[1:] + sig7)
            negs.append(bytes([pk[0] ^ 1]) + pk[1:] + msg + sig7)
            for n in negs:
                (work / "vneg").write_bytes(n)
                r = run(work, "verify", IMG / "verify", work / "vneg", "--sig-bytes", S7)
                report["negatives"] += 1
                if not (r["status"] == "halt" and r["exit"] == 0):
                    report["negatives_rejected"] += 1
                vmax_blocks, vmax_cycles = max(vmax_blocks, r["compressions"]), max(vmax_cycles, r["cycles"])
                report["verify_runs"].append(dict(blocks=r["compressions"], cycles=r["cycles"], neg=True))
            krec["messages"].append(dict(msg=msg.hex(), sign_blocks=sg["compressions"], sign_trials=strials,
                                         verify_blocks=v["compressions"], verify_cycles=v["cycles"],
                                         parent_verify_cycles=pv["cycles"], last_byte=f"{sig[S7]:02x}"))
        report["keys"].append(krec)
    report["cap_failure"] = cap_test(work, kl_, sl_, report["keys"], report["keygen_build_blocks"])
    report["verify_max_blocks"] = vmax_blocks
    report["verify_max_cycles"] = vmax_cycles
    report["verify_runs"] = len(report["verify_runs"])
    print(json.dumps(report, indent=1))
    assert vmax_blocks <= VERIFY_MAX_BLOCKS and vmax_cycles <= C7
    assert report["negatives_rejected"] == report["negatives"]
    print("ALL TESTS PASSED")


if __name__ == "__main__":
    main()
