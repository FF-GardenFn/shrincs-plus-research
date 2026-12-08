"""Carry1 stage 2: emulation tests of the new sign and verify images (run build.py first).

    python3 -B test.py [--work DIR] [--keys N] [--msgs M] [--img DIR] [--quick]

Keys sk_k = SHA-256("carry1 test key k"), messages SHA-256("carry1 test message k/j"); defaults 3 x 3. Key
generation is the leader's image, unchanged (images/keygen = images/leader_keygen byte for byte). Per key and
message:
  1. the leader's signer (images/leader_sign): its 2,881 bytes equal sigformat.encode(OLD, its NARR, its CTRS);
  2. the new signer: halts 0, writes 2,874 bytes = sigformat.encode(NEW, its NARR, its CTRS); counters below
     htMaxCtr; TG = node_split of the two top halves TBL(8, 0), TBL(8, 1); TGT = TG[1 - b] with b = pos >> 36 (DIG);
     NARR[179] = TBL(8, 1 - b) and its digits = TGT; HT_PARAMS +32, +40, +48, +56, +112 = fragments.rank_fields
     and every other HT_PARAMS field = the leader's; its NARR equals the leader signer's except the WOTS chain and
     step-1 nodes (9..12, 59..138);
  3. the new verifier accepts (pk, msg, sig) with exactly one digest per layer (hash log): each digest's counter is
     the signature's, its digit (wots_rank.decode_pair) is TGT[l], and no smaller counter gives the target digit
     (the signer's first-counter rule, recomputed with SHA-256 over the same frame); after the run NARR equals the
     signer's full NARR (node 179 spliced back whole) and DIGV = TGT;
  4. negatives, all rejected (one batch run): every single-bit flip of the SMALL block (bits 0..1188) and of the last
     40 bytes (bits 22672..22991, the pad bit included); each counter + its radix (the codec cannot carry a counter
     >= its radix: the encoder's carry lands in the next digit); sq = 63 (when the honest digits then give
     q >= 69 * 2^63 the rejection must come from the range check, one block before the root hash: blocks = honest - 1);
     sq + 64 and a set pad bit (rejected by unpack, before any hash); a flipped message bit; a flipped key bit;
     SMALL = 2^1189 - 1 (out of range, rejected by unpack); and, on every layer, a counter whose digest the dense
     decoder rejects (x >= K*T*N, found by search): the verifier must reject with exactly that layer's digest as
     its last layer digest (one probe, no retry). Block counts at rejection are asserted: 0 (codec), 1 (message
     gate), STOP_DENSE = 445, 981, 1517, 1935 (dense reject on layer 0..3), STOP_RANGE = 2343 (q >= 69 * 2^63: after
     the layer-3 leaf hash, before any climb hash), 2352 (root compare); every negative stops at one of them.
Measured over every verify run, the rejecting ones included: blocks (<= 2,352) and cycles (<= 574,800), with the
cycle breakdown of the honest runs (table build, unranks, checks, the rest) and the signer's blocks and cycles beside
the leader's. Last line: ALL CARRY1 TESTS PASSED.
"""
from pathlib import Path
import argparse, hashlib, json, statistics, subprocess, sys, time
import sigformat as SF, wots_rank as R, fragments as F, flows as FL, leanwords as L

HERE = Path(__file__).resolve().parent
WORK_DEFAULT = Path("./work/carry1-asm")
S_OLD, S_NEW = 2881, 2874
MAX_BLOCKS = 2352
# Where a run of the verifier can stop, in blocks issued (the ideal `verifyIdeal` / `verifyHtLoop` stops at the same
# points): 0 = the codec rejects (pad bit, SMALL out of range, a top digit at or above its radix), 1 = the message
# gate, STOP_DENSE[l] = layer l's digest rejected by the dense decoder (its digest is the last block), STOP_RANGE =
# the top node's range check (after the layer-3 leaf hash, before any climb hash), 2352 = the root compare.
HT_START = 444                                            # H_msg 1 + BGS 443 (BGS_VERIFY_BLOCKS)
LAYER_V, LAYER_H, LEAF_BLOCKS = (521, 521, 402, 402), (9, 9, 10, 9), 6


def layer_cost(l):        # one digest, V chain steps, the leaf, the climb (merged layers stop one level short)
    return 1 + LAYER_V[l] + LEAF_BLOCKS + (LAYER_H[l] - 1 if l < 3 else LAYER_H[l])


STOP_DENSE = [HT_START + sum(layer_cost(i) for i in range(l)) + 1 for l in range(4)]
STOP_RANGE = HT_START + sum(layer_cost(i) for i in range(3)) + 1 + LAYER_V[3] + LEAF_BLOCKS
STOPS = {0, 1, *STOP_DENSE, STOP_RANGE, MAX_BLOCKS}
assert HT_START + sum(layer_cost(l) for l in range(4)) == MAX_BLOCKS
assert [sum(layer_cost(i) for i in range(l, 4)) for l in (3, 2, 1, 0)] == [418, 836, 1372, 1908]   # the ideal's htVerBound
assert STOP_DENSE == [445, 981, 1517, 1935] and STOP_RANGE == 2343
C_NEW = 574800                           # 200 * 2,874
VR_HT_ECALL, SG_HT_ECALL = 0x14E8, 0x1450   # verify word 314, sign word 276: the layer digest's HASH
ALL = 0xFFFFFFFE


def compile_runner(work):
    work.mkdir(parents=True, exist_ok=True)
    subprocess.run(["clang", "-O2", "-Wall", "-o", str(work / "c1run"), str(HERE / "c1run.c")], check=True)


def run(work, mode, img, inp, *opts, batch=False):
    p = subprocess.run([str(work / "c1run"), mode, str(img) + ".code", str(img) + ".data", str(inp), *map(str, opts)],
                       capture_output=True, text=True)
    if p.returncode:
        raise SystemExit(f"c1run failed: {p.stderr}")
    lines = [json.loads(x) for x in p.stdout.strip().splitlines()]
    return lines if batch else lines[-1]


def u64(b, o):
    return int.from_bytes(b[o:o + 8], "little")


def measure_lines(path):
    return [tuple(map(int, x.split())) for x in Path(path).read_text().splitlines()]


def first_counter_check(frame, l, target, c):
    """No counter below c makes the target decoder accept; c does."""
    N, Tl, lim = R.N_HTX(l), R.htT(l), R.limit(l)
    f = bytearray(frame)

    def hit(cc):      # the digit of decode_pair without the unrank (wots_rank.decode_pair's accept and digit)
        f[3:6] = cc.to_bytes(3, "little")
        x = R.hwots_x136(hashlib.sha256(bytes(f)).digest())
        return x < lim and (x // N) % Tl == target
    assert int.from_bytes(frame[3:6], "little") == c
    assert hit(c), (l, c)
    for cc in range(c):
        assert not hit(cc), ("an earlier counter hits the target", l, cc, c)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--work", default=str(WORK_DEFAULT))
    ap.add_argument("--keys", type=int, default=3)
    ap.add_argument("--msgs", type=int, default=3)
    ap.add_argument("--img", help="test these sign/verify images (planted-defect runs)")
    ap.add_argument("--quick", action="store_true", help="fewer flips (planted-defect runs)")
    args = ap.parse_args()
    work = Path(args.work)
    t0 = time.time()
    compile_runner(work)
    IMG = HERE / "images"
    NI = Path(args.img) if args.img else IMG
    lay = json.loads((IMG / "layout.json").read_text())
    lab_s = {k: int(v, 16) for k, v in lay["sign"]["labels"].items()}
    lab_v = {k: int(v, 16) for k, v in lay["verify"]["labels"].items()}
    VRL = {k: v for k, v in L.label_map("VR").items()}
    assert (IMG / "keygen.code").read_bytes() == (IMG / "leader_keygen.code").read_bytes()
    rep = dict(runs=[], negatives=0, negatives_rejected=0, verify_runs=0, special={})
    vmax_b = vmax_c = 0
    worst = None
    breakdown = []
    for k in range(args.keys):
        sk = hashlib.sha256(b"carry1 test key %d" % k).digest()
        (work / "sk").write_bytes(sk)
        kg = run(work, "keygen", IMG / "keygen", work / "sk", "--out", work / "pk", 16)
        assert kg["status"] == "halt" and kg["exit"] == 0
        pk = (work / "pk").read_bytes()
        for j in range(args.msgs):
            msg = hashlib.sha256(b"carry1 test message %d/%d" % (k, j)).digest()
            (work / "skmsg").write_bytes(sk + msg)
            # 1. the leader's signer
            ls = run(work, "sign", IMG / "leader_sign", work / "skmsg", "--out", work / "lsig", S_OLD,
                     "--dump", 0x3000, 5760, work / "lnarr", "--dump", 0x1350, 64, work / "lctrs",
                     "--dump", 0x2C00, 512, work / "lhtp")
            assert ls["exit"] == 0
            lnodes = SF.narr_nodes((work / "lnarr").read_bytes())
            assert SF.encode(SF.OLD, lnodes, SF.ctrs((work / "lctrs").read_bytes())) == (work / "lsig").read_bytes()
            # 2. the new signer
            wl = ["--wlog", 0, 0x1000000, work / "sg.wlog"] if (k, j) == (0, 0) else []
            sg = run(work, "sign", NI / "sign", work / "skmsg", "--out", work / "sig", S_NEW,
                     "--dump", 0x3000, 5760, work / "narr", "--dump", 0x1350, 64, work / "ctrs",
                     "--dump", 0x2E00, 256, work / "ram", "--dump", 0x1240, 32, work / "dig",
                     "--dump", 0x20040, 64, work / "tbl8", "--dump", 0x2C00, 512, work / "htp", *wl)
            assert sg["status"] == "halt" and sg["exit"] == 0, sg
            sig = (work / "sig").read_bytes()
            nodes = SF.narr_nodes((work / "narr").read_bytes())
            ctr = SF.ctrs((work / "ctrs").read_bytes())
            assert all(c < m for c, m in zip(ctr, SF.HT_MAXCTR)), ctr
            assert SF.encode(SF.NEW, nodes, ctr) == sig, "signature differs from the reference encoding"
            ram, tbl = (work / "ram").read_bytes(), (work / "tbl8").read_bytes()
            TG = [[u64(ram, 40 * h + 8 * i) for i in range(5)] for h in (0, 1)]
            TGT = [u64(ram, 0x60 + 8 * l) for l in range(4)]
            for h in (0, 1):
                x = u64(tbl, 32 * h) | u64(tbl, 32 * h + 8) << 64
                assert u64(tbl, 32 * h + 16) == 0
                _, _, ds, sq = SF.split(x)
                assert TG[h] == list(ds) + [sq], (h, TG[h])
            b = u64((work / "dig").read_bytes(), 0) >> 63
            assert TGT == TG[1 - b][:4]
            x179 = u64(tbl, 32 * (1 - b)) | u64(tbl, 32 * (1 - b) + 8) << 64
            assert nodes[179] == x179 and list(SF.split(x179)[2]) == TGT
            htp, lhtp = (work / "htp").read_bytes(), (work / "lhtp").read_bytes()
            for l in range(4):
                f = F.rank_fields(l)
                for off, v in ((32, f["N_lo"]), (40, f["N_hi"]), (48, f["D"]), (56, f["KT"]), (112, f["T"])):
                    assert u64(htp, 128 * l + off) == v
                for off in range(0, 128, 8):
                    if off not in (32, 40, 48, 56, 112):
                        assert u64(htp, 128 * l + off) == u64(lhtp, 128 * l + off), (l, off)
            diff = {i for i in range(180) if nodes[i] != lnodes[i]}
            assert diff <= set(range(9, 13)) | set(range(59, 139)), sorted(diff)
            # 3. the new verifier, honest
            (work / "vin").write_bytes(pk + msg + sig)
            meas = []
            for name, addr_, clob in (("cinit", lab_v["cinit"], ALL), ("build", lab_v["wots_build_dp"], F.CLOB["wots_build_dp"]),
                                      ("check", lab_v["check_hwots_carry"], F.CLOB["check_hwots_carry"]),
                                      ("unrank", lab_v["wots_unrank"], F.CLOB["wots_unrank"]),
                                      ("unpack", VRL["unpack_sig"], ALL), ("tree", VRL["ht_ver_tree"], ALL),
                                      ("splice", lab_v["rsn179"], ALL)):
                meas += ["--measure", hex(addr_), hex(clob), work / f"m_{name}.txt"]
            wl = ["--wlog", 0, 0x1000000, work / "vf.wlog"] if (k, j) == (0, 0) else []
            v = run(work, "verify", NI / "verify", work / "vin", "--sig-bytes", S_NEW,
                    "--log-hash", hex(VR_HT_ECALL), hex(VR_HT_ECALL + 4), work / "vht.hlog",
                    "--dump", 0x3000, 5760, work / "vnarr", "--dump", 0x2E00, 256, work / "vram", *meas, *wl)
            assert v["status"] == "halt" and v["exit"] == 0, ("the new verifier rejected the new signature", v)
            assert v["compressions"] <= MAX_BLOCKS and v["cycles"] <= C_NEW, v
            M = {n: measure_lines(work / f"m_{n}.txt") for n in ("cinit", "build", "check", "unrank", "unpack", "tree", "splice")}
            for n in ("build", "check", "unrank"):
                assert not any(m[2] for m in M[n]), (n, "register contract")
            assert (len(M["cinit"]), len(M["build"]), len(M["check"]), len(M["unrank"]), len(M["tree"])) == (1, 2, 4, 4, 4)
            bd = dict(total=v["cycles"], dp_builds=sum(m[0] for m in M["build"]), unranks=sum(m[0] for m in M["unrank"]),
                      checks=sum(m[0] for m in M["check"]), cinit=M["cinit"][0][0], unpack=M["unpack"][0][0],
                      splice_hooks=sum(m[0] for m in M["splice"]), splice_calls=len(M["splice"]))
            bd["rest"] = bd["total"] - bd["dp_builds"] - bd["unranks"] - bd["checks"]
            breakdown.append(bd)
            vn = SF.narr_nodes((work / "vnarr").read_bytes())
            assert vn == nodes, "the verifier's NARR after the run differs from the signer's"
            vram = (work / "vram").read_bytes()
            assert [u64(vram, 0xC0 + 8 * l) for l in range(4)] == TGT
            hl = [line.split() for line in (work / "vht.hlog").read_text().splitlines()]
            assert len(hl) == 4, len(hl)
            for l, (pc, n, inp, ans) in enumerate(hl):
                frame, a = bytes.fromhex(inp), bytes.fromhex(ans)
                assert hashlib.sha256(frame).digest() == a
                d = R.decode_pair(l, a)
                assert d is not None and d[1] == TGT[l]
                first_counter_check(frame, l, TGT[l], ctr[l])
            # the leader's verifier on the leader's signature, for the cycle comparison
            (work / "lvin").write_bytes(pk + msg + (work / "lsig").read_bytes())
            lv = run(work, "verify", IMG / "leader_verify", work / "lvin", "--sig-bytes", S_OLD)
            assert lv["exit"] == 0
            # 4. negatives
            d = SF.decode(SF.NEW, sig)
            small = SF.small_value(SF.NEW, sig)
            sq_idx = len(SF.NEW.radices) - 1
            # 4a. a counter whose digest the dense decoder rejects (x >= K*T*N), on every layer: the verifier must stop
            #     at exactly that layer's digest (its HASH log ends there; STOP_DENSE[l] blocks) and reject
            for l in range(4):
                f, lim = bytearray(bytes.fromhex(hl[l][2])), R.limit(l)
                cneg = next((cc for cc in range(SF.HT_MAXCTR[l]) if not f.__setitem__(slice(3, 6), cc.to_bytes(3, "little"))
                             and R.hwots_x136(hashlib.sha256(bytes(f)).digest()) >= lim), None)
                if cneg is None:
                    continue
                s2 = small + (cneg - ctr[l]) * SF.digit_weight(SF.NEW, l)
                (work / "vrej").write_bytes(pk + msg + SF.with_small(SF.NEW, sig, s2))
                r_ = run(work, "verify", NI / "verify", work / "vrej", "--sig-bytes", S_NEW,
                         "--log-hash", hex(VR_HT_ECALL), hex(VR_HT_ECALL + 4), work / "vrej.hlog")
                lines = (work / "vrej.hlog").read_text().splitlines()
                assert r_["exit"] != 0 and len(lines) == l + 1, ("dense reject not at layer", l, r_, len(lines))
                assert R.hwots_x136(bytes.fromhex(lines[-1].split()[3])) >= lim
                assert r_["compressions"] == STOP_DENSE[l], ("dense reject stop", l, r_["compressions"])
                rep["negatives"] += 1
                rep["negatives_rejected"] += 1
                rep["verify_runs"] += 1
                rep["special"].setdefault(f"dense reject layer {l}", []).append(r_["compressions"])
                if r_["cycles"] > vmax_c:
                    worst = ("dense reject", l, k, j, r_["cycles"])
                vmax_b, vmax_c = max(vmax_b, r_["compressions"]), max(vmax_c, r_["cycles"])
            negs = []
            bits = list(range(SF.NEW.small_bits)) + list(range(8 * (S_NEW - 40), 8 * S_NEW))
            if args.quick:
                bits = [0, 1, 37, 600, 1188, 22700, 22990, 22991]
            for bit in bits:
                bb = bytearray(sig)
                bb[bit >> 3] ^= 1 << (bit & 7)
                negs.append(("flip", bit, bytes(bb)))
            for l in range(4):
                s2 = small + SF.NEW.radices[l] * SF.digit_weight(SF.NEW, l)
                if s2 < 1 << SF.NEW.small_bits:
                    negs.append(("counter+radix", l, SF.with_small(SF.NEW, sig, s2)))
            g, r, ds, sq = SF.split(nodes[179])
            if sq != 63:
                s2 = small + (63 - sq) * SF.digit_weight(SF.NEW, sq_idx)
                negs.append(("sq=63 q>=limit" if SF.recompose(g, r, ds, 63) is None else "sq=63", sq, SF.with_small(SF.NEW, sig, s2)))
            s2 = small + 64 * SF.digit_weight(SF.NEW, sq_idx)
            if s2 < 1 << SF.NEW.small_bits:
                negs.append(("sq+64", sq, SF.with_small(SF.NEW, sig, s2)))
            pb = bytearray(sig)
            pb[S_NEW - 1] |= 0x80
            negs.append(("pad", 22991, bytes(pb)))
            negs.append(("small = 2^1189 - 1", 0, SF.with_small(SF.NEW, sig, (1 << SF.NEW.small_bits) - 1)))
            negs.append(("msg", 0, sig))
            negs.append(("pk", 0, sig))
            blob = b""
            for kind, arg, s_ in negs:
                pk_ = bytes([pk[0] ^ 1]) + pk[1:] if kind == "pk" else pk
                m_ = bytes([msg[0] ^ 1]) + msg[1:] if kind == "msg" else msg
                blob += pk_ + m_ + s_
            blob += pk + msg + sig                       # the honest input last, as a batch-mode control
            (work / "vneg").write_bytes(blob)
            out = run(work, "verify", NI / "verify", work / "vneg", "--sig-bytes", S_NEW, "--batch", len(negs) + 1, batch=True)
            assert out[-1]["exit"] == 0 and out[-1]["cycles"] == v["cycles"] and out[-1]["compressions"] == v["compressions"]
            accepted = []
            for (kind, arg, _), r_ in zip(negs, out):
                rep["negatives"] += 1
                if r_["status"] == "halt" and r_["exit"] == 0:
                    accepted.append((kind, arg))
                else:
                    rep["negatives_rejected"] += 1
                if kind == "sq=63 q>=limit":
                    assert r_["compressions"] == STOP_RANGE, ("q >= 69*2^63 not rejected at the splice", r_)
                if kind in ("pad", "sq+64", "small = 2^1189 - 1") or (kind == "flip" and arg == 22991):
                    assert r_["compressions"] == 0, (kind, "not rejected by unpack", r_)
                if kind in ("counter+radix", "pk"):
                    assert r_["compressions"] in (MAX_BLOCKS, *STOP_DENSE), (kind, r_)
                assert r_["compressions"] in STOPS, ("a rejection between the legal stopping points", kind, arg, r_)
                rep["special"].setdefault(kind if kind != "flip" else ("flip pad" if arg == 22991 else "flip"), []).append(r_["compressions"])
                if r_["cycles"] > vmax_c:
                    worst = (kind, arg, k, j, r_["cycles"])
                vmax_b, vmax_c = max(vmax_b, r_["compressions"]), max(vmax_c, r_["cycles"])
            if v["cycles"] > vmax_c:
                worst = ("honest", 0, k, j, v["cycles"])
            vmax_b, vmax_c = max(vmax_b, v["compressions"]), max(vmax_c, v["cycles"])
            rep["verify_runs"] += len(negs) + 2
            rep["runs"].append(dict(k=k, j=j, pk=pk.hex()[:16], sign_blocks=sg["compressions"], sign_cycles=sg["cycles"],
                                    leader_sign_blocks=ls["compressions"], leader_sign_cycles=ls["cycles"],
                                    verify_blocks=v["compressions"], verify_cycles=v["cycles"],
                                    leader_verify_cycles=lv["cycles"], counters=ctr, targets=TGT, sq=sq,
                                    negatives=len(negs), accepted=accepted))
            print(f"k {k} j {j}: sign {sg['compressions']} blocks / {sg['cycles']} cycles (leader {ls['compressions']} / "
                  f"{ls['cycles']}); verify {v['compressions']} blocks / {v['cycles']} cycles (leader {lv['cycles']}); "
                  f"counters {ctr}; {len(negs)} negatives, {len(accepted)} accepted", flush=True)
            if (k, j) == (0, 0):
                rep["wlog"] = {}
                for nm, img_, inp, extra in (("sign", IMG / "leader_sign", work / "skmsg", []),
                                             ("verify", IMG / "leader_verify", work / "lvin", ["--sig-bytes", S_OLD])):
                    run(work, nm, img_, inp, *extra, "--wlog", 0, 0x1000000, work / f"l_{nm}.wlog")
                    def rs(p):
                        out_ = set()
                        for line in Path(p).read_text().splitlines():
                            lo, hi = (int(t, 16) for t in line.split())
                            out_ |= set(range(lo >> 4, (hi + 15) >> 4))
                        return out_
                    new_only = rs(work / ("sg.wlog" if nm == "sign" else "vf.wlog")) - rs(work / f"l_{nm}.wlog")
                    allowed = [(0x2C00, 0x3000)] + F.LEADER.g0.regions() + F.LEADER.g1.regions() + [(0xFFE000, 0xFFEE00)]
                    bad = [hex(g16 << 4) for g16 in sorted(new_only) if not any(a <= g16 << 4 < b_ for a, b_ in allowed)]
                    assert not bad, (nm, "writes outside the leader's and the new regions", bad[:8])
                    lows = [g16 << 4 for g16 in new_only if (g16 << 4) >= 0xFFE000]
                    rep["wlog"][nm] = dict(new_16B_granules=len(new_only), lowest_new_stack=hex(min(lows)) if lows else None)
    rep["verify_max_blocks"], rep["verify_max_cycles"], rep["worst"] = vmax_b, vmax_c, worst
    rep["margin_cycles"] = C_NEW - vmax_c
    rep["breakdown_max"] = {key: max(b_[key] for b_ in breakdown) for key in breakdown[0]}
    rep["breakdown_mean"] = {key: round(statistics.mean(b_[key] for b_ in breakdown)) for key in breakdown[0]}
    rep["special"] = {kk: dict(n=len(vv), blocks=sorted(set(vv))) for kk, vv in rep["special"].items()}
    rep["seconds"] = round(time.time() - t0, 1)
    print(json.dumps({kk: vv for kk, vv in rep.items() if kk != "runs"}, indent=1))
    assert rep["negatives_rejected"] == rep["negatives"], "a negative was accepted"
    assert vmax_b <= MAX_BLOCKS and vmax_c <= C_NEW
    print(f"verify runs {rep['verify_runs']}: max {vmax_b} blocks (<= {MAX_BLOCKS}), max {vmax_c} cycles (<= {C_NEW}, "
          f"margin {C_NEW - vmax_c}); {rep['negatives_rejected']}/{rep['negatives']} negatives rejected; {rep['seconds']} s")
    print("ALL CARRY1 TESTS PASSED")


if __name__ == "__main__":
    main()
