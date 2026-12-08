"""p851: end-to-end test of the 2,851-byte dense images (build/f5d_*) against the accepted tree's own images
(images/f5_*: organizer master 76f70a6ac409, pull request 483 merged, 2,852 bytes), in our interpreter.

    python3 -B test_p851.py [--keys 3] [--msgs 3] [--flips all|N] [--work DIR] [--sign-code F] [--verify-code F]
                            [--sign-data F] [--verify-data F] [--quiet] [--no-unit] [--json F]

Ported from ../../p852/asm/test_p852.py. Same checks (unit test of the decoder; keygen; both signers and verifiers;
every digest trial of both signers, same requests and answers for the counters both tried, dense_ref on ours; the
Merkle region against the base's; the verifier's four digests = the signer's winners; all single-bit flips; tail
cut-off cases; forced digests), on 483's wire: tail = sum sym_i 155^i + 155^177 (ctrHi + 106964 topBits), topBits =
salt (0..128) ++ counter lows (18 bits at 129/147/165/183) ++ leftover middle bits (ours 3 at 201..203, the base's
6 at 201..206). New: the whole middle-bit field (allMid) of every signature against the base's, field by field
(uncarried and slot 41 equal, carried slots the base's shifted by 15 - P), which checks the leftover bits; and
topBits < 2^204 (the unused bits of the top middle byte are zero).
Last line ALL P851 TESTS PASSED, or P851 TEST FAILED: <first failure>.
"""
from pathlib import Path
import argparse, hashlib, json, math, random, subprocess, sys, time

import dense_ref as D
import params as PR
import unit_dense as U

HERE = Path(__file__).resolve().parent
IMG, BUILD = HERE / "images", HERE / "build"
WORK_DEFAULT = Path("./work/p851-asm")
S, S_N = PR.SIG_BYTES, 2852
C = PR.CLAIM_C
VERIFY_COMPS, VERIFY_COMPS_N = PR.VERIFY_BLOCK_CAP, 2339
KEYGEN_COMPS, SIGN_DET_COMPS = 355071, 3462630                # N's Spec.lean
SIGN_DIGEST_PCS = (0x2520, 0x2908)                             # ht_sign's and gc_l3's digest HASH (N's addresses)
VERIFY_DIGEST_PC = 0x2014                                      # ht_verify's digest HASH
N_TAIL_AT, N_TOP_BITS, N_MID_BYTES, N_P = 2663, 207, 60, [13, 13, 12, 11]   # the base (483) wire
# mMid fields (offset, width) in order: mmU, mm0c (slot 5), mm0u, mm1c (15), mm1u, mm2c (25), mm2u, mm3c (34), mm3u, mm4c (41)
N_MM = [(0, 40), (40, 11), (51, 72), (123, 11), (134, 72), (206, 12), (218, 64), (282, 13), (295, 48), (343, 8)]
D_MM = [(0, 40), (40, 9), (49, 72), (121, 9), (130, 72), (202, 9), (211, 64), (275, 9), (284, 48), (332, 8)]
CARRIED_FIELD = {1: 0, 3: 1, 5: 2, 7: 3}                       # mMid field index -> layer of the carried slot
M64 = (1 << 64) - 1


class TestFailure(Exception):
    pass


def check(cond, what):
    if not cond:
        raise TestFailure(what)


def run(exe, mode, code, data, inp, *opts):
    p = subprocess.run([str(exe), mode, str(code), str(data), str(inp), *map(str, opts)], capture_output=True, text=True)
    if p.returncode:
        raise TestFailure(f"f5run {mode} exited {p.returncode}: {p.stderr.strip()}")
    return [json.loads(x) for x in p.stdout.strip().splitlines()]


def accepted(r):
    return r["status"] == "halt" and r["exit"] == 0


def blocks_of(n):
    return max(1, (n + 63) // 64)          # the contract's HASH: one compression per 64 input bytes


def read_log(path):
    out = []
    for line in Path(path).read_text().splitlines():
        pc, n, inp, ans = line.split()
        out.append((int(pc, 16), int(n), bytes.fromhex(inp), bytes.fromhex(ans)))
    return out


def words(b):
    return [int.from_bytes(b[8 * i:8 * i + 8], "little") for i in range(len(b) // 8)]


def x_of(ans):
    w = words(ans)
    q = (w[2] % 5 + w[3] % 5) % 5
    return w[0] + (((w[1] & ((1 << 61) - 1)) | q << 61) << 64)


def digest_trials(log):
    """layer -> [(ctr, request, answer)] of the WOTS digest requests (frame word 0 = 36 + 256 l + 2^24 ctr)."""
    out = {l: [] for l in range(4)}
    for pc, n, inp, ans in log:
        w0 = int.from_bytes(inp[:8], "little")
        if n == 64 and w0 & 0xFF == 36:
            out[(w0 >> 8) & 0xF].append(((w0 >> 24) & 0xFFFFFF, inp, ans))
    return out


def tail_fields(sig, at, top_bits, mid_bytes):
    """483's tail: syms, ctrHi, topBits, the four counters, the salt and allMid (middle region ++ leftover)."""
    t = int.from_bytes(sig[at:at + PR.TAIL_BYTES], "little")
    q, rest = t % PR.SYM_RADIX ** PR.N_SYMS, t // PR.SYM_RADIX ** PR.N_SYMS
    h, top = rest % PR.CTR_HI_RADIX, rest // PR.CTR_HI_RADIX
    f = dict(syms=q, ctrHi=h, top=top, salt=top & ((1 << 129) - 1))
    his = [h % 22, h // 22 % 22, h // 484 % 17, h // 8228]
    for l in range(4):
        f[f"ctr{l}"] = ((top >> (129 + 18 * l)) & ((1 << 18) - 1)) + (his[l] << 18)
    nmid = 8 * mid_bytes
    left = top >> 201
    f["allMid"] = int.from_bytes(sig[PR.MID_AT:PR.MID_AT + mid_bytes], "little") | (left << nmid)
    f["top_ok"] = top < (1 << top_bits)
    return f


def bits(b, lo, n):
    return (int.from_bytes(b, "little") >> lo) & ((1 << n) - 1)


def merkle_slots(carried_w):
    """slot -> (bit offset in the Merkle region, width): 42 slots in index order, carried and slot 41 96 bits."""
    out, o = {}, 0
    for j in range(42):
        wd = 96 if j in carried_w or j == 41 else 112
        out[j] = (o, wd)
        o += wd
    assert o == 4624
    return out


def flip(sig, bit):
    b = bytearray(sig)
    b[bit // 8] ^= 1 << (bit % 8)
    return bytes(b)


def set_tail(sig, v):
    return sig[:PR.TAIL_AT] + v.to_bytes(PR.TAIL_BYTES, "little") + sig[PR.TAIL_AT + PR.TAIL_BYTES:]


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--work", default=str(WORK_DEFAULT))
    ap.add_argument("--keys", type=int, default=3)
    ap.add_argument("--msgs", type=int, default=3)
    ap.add_argument("--flips", default="all", help="'all' bits of signature 0 and 400 of each other; or N per signature")
    ap.add_argument("--sign-code", default=str(BUILD / "f5d_sign.code"))
    ap.add_argument("--sign-data", default=str(BUILD / "f5d_sign.data"))
    ap.add_argument("--verify-code", default=str(BUILD / "f5d_verify.code"))
    ap.add_argument("--verify-data", default=str(BUILD / "f5d_verify.data"))
    ap.add_argument("--quiet", action="store_true")
    ap.add_argument("--no-unit", action="store_true")
    ap.add_argument("--json", default=None, help="write the report here")
    a = ap.parse_args(argv)
    work = Path(a.work)
    work.mkdir(parents=True, exist_ok=True)
    out = (lambda *x: None) if a.quiet else print
    exe = work / "f5run"
    src = HERE / "f5run.c"
    if not exe.exists() or exe.stat().st_mtime < src.stat().st_mtime:
        subprocess.run(["cc", "-O2", "-Wall", "-o", str(exe), str(src)], check=True)
    kc, kd = BUILD / "f5d_keygen.code", BUILD / "f5d_keygen.data"
    sc, sd, vc, vd = (Path(x) for x in (a.sign_code, a.sign_data, a.verify_code, a.verify_data))
    nsc, nsd, nvc, nvd = IMG / "f5_sign.code", IMG / "f5_sign.data", IMG / "f5_verify.code", IMG / "f5_verify.data"
    lab = json.loads((IMG / "labels.json").read_text())["labels"]
    dec_entry = lab["verify"]["wots_eval_digest"]
    rep = dict(runs=[], flips=0, tails=0, forced=0, verify_max_cycles=0, neg_max_cycles=0)
    t0 = time.time()
    try:
        if not a.no_unit:
            try:
                stats, nvec = U.run_unit(work, vc, data=vd)
            except U.UnitFailure as e:
                raise TestFailure(f"decoder unit test: {e}")
            rep["unit"] = {l: dict(valid_max=s["max_valid"], rejected_max=s["max_invalid"]) for l, s in stats.items()}
            out(f"unit: {nvec} answers agree with dense_ref; valid max "
                f"{' / '.join(str(s['max_valid']) for s in stats.values())}, rejected max "
                f"{max(s['max_invalid'] for s in stats.values())}")
        carried = {5: 0, 15: 1, 25: 2, 34: 3}
        slots = merkle_slots(carried)
        sigs = []
        trials_all = [[] for _ in range(4)]
        for k in range(a.keys):
            sk = hashlib.sha256(b"f5 test key %d" % k).digest()
            (work / "sk").write_bytes(sk)
            kg = run(exe, "keygen", kc, kd, work / "sk", "--out", work / "pk", 16)[0]
            check(accepted(kg) and kg["compressions"] == KEYGEN_COMPS, f"keygen {k}: {kg}")
            pk = (work / "pk").read_bytes()
            for j in range(a.msgs):
                tag = f"{k}/{j}"
                msg = hashlib.sha256(b"f5 test message %d/%d" % (k, j)).digest()
                (work / "skmsg").write_bytes(sk + msg)
                rn = run(exe, "sign", nsc, nsd, work / "skmsg", "--out", work / "sigN", S_N,
                         "--log-hash", *SIGN_DIGEST_PCS, work / "slogN")[0]
                rd = run(exe, "sign", sc, sd, work / "skmsg", "--out", work / "sigD", S,
                         "--log-hash", *SIGN_DIGEST_PCS, work / "slogD")[0]
                check(accepted(rn), f"N sign {tag}: {rn}")
                check(accepted(rd), f"our sign {tag}: {rd}")
                sigN, sig = (work / "sigN").read_bytes(), (work / "sigD").read_bytes()
                check(len(sig) == S, "signature length")
                (work / "vinN").write_bytes(pk + msg + sigN)
                (work / "vin").write_bytes(pk + msg + sig)
                vn = run(exe, "verify", nvc, nvd, work / "vinN", "--sig-bytes", S_N)[0]
                check(accepted(vn) and vn["compressions"] == VERIFY_COMPS_N, f"N verify {tag}: {vn}")
                vr = run(exe, "verify", vc, vd, work / "vin", "--sig-bytes", S, "--max-cycles", C + 1,
                         "--log-hash", 0x1000, 0x3000, work / "vlog")[0]
                check(accepted(vr), f"our verify {tag} rejected the honest signature: {vr}")
                check(vr["compressions"] == VERIFY_COMPS, f"our verify {tag}: {vr['compressions']} blocks")
                check(vr["cycles"] <= C, f"our verify {tag}: {vr['cycles']} cycles")
                rep["verify_max_cycles"] = max(rep["verify_max_cycles"], vr["cycles"])
                # 3. the digest trials
                tn, td = digest_trials(read_log(work / "slogN")), digest_trials(read_log(work / "slogD"))
                fN = tail_fields(sigN, N_TAIL_AT, N_TOP_BITS, N_MID_BYTES)
                fD = tail_fields(sig, PR.TAIL_AT, PR.TOP_BITS, PR.MID_BYTES)
                check(fD["top_ok"] and fN["top_ok"], f"{tag}: topBits not below 2^{PR.TOP_BITS} (leftover byte's unused bits)")
                check(fN["salt"] == fD["salt"], f"{tag}: salt differs from the base's")
                # the middle bits: cMid (135) then mMid; every Merkle field against the base's
                mN, mD = fN["allMid"] >> 135, fD["allMid"] >> 135
                check(fD["allMid"] >> PR.ALL_MID_BITS == 0, f"{tag}: allMid wider than {PR.ALL_MID_BITS} bits")
                for fi, ((on, wn), (od, wd)) in enumerate(zip(N_MM, D_MM)):
                    xn, xd = (mN >> on) & ((1 << wn) - 1), (mD >> od) & ((1 << wd) - 1)
                    want = xn >> (wn - wd) if fi in CARRIED_FIELD else xn
                    check(xd == want, f"{tag}: middle field {fi} ({'carried' if fi in CARRIED_FIELD else 'slot 41' if fi == 9 else 'uncarried'}) "
                          f"{xd:#x}, the base's gives {want:#x}")
                tot_n = tot_d = 0
                for l in range(4):
                    ctrs_d = [c for c, _, _ in td[l]]
                    ctrs_n = [c for c, _, _ in tn[l]]
                    check(ctrs_d == list(range(fD[f"ctr{l}"] + 1)), f"{tag} layer {l}: our trials {len(ctrs_d)} "
                          f"(last {ctrs_d[-1] if ctrs_d else None}) vs tail ctr {fD[f'ctr{l}']}")
                    check(ctrs_n == list(range(fN[f"ctr{l}"] + 1)), f"{tag} layer {l}: N's trials vs N's tail")
                    for (c1, q1, a1), (c2, q2, a2) in zip(tn[l], td[l]):
                        check(q1 == q2 and a1 == a2, f"{tag} layer {l} ctr {c1}: request or answer differs from N's")
                    sh = D.LAYERS[l]
                    X = [x_of(ans) for _, _, ans in td[l]]
                    t = sh.label(X[-1] & M64, X[-1] >> 64)
                    check(sh.accept(X[-1] & M64, X[-1] >> 64, t), f"{tag} layer {l}: last trial not valid")
                    for x in X[:-1]:
                        check(not sh.accept(x & M64, x >> 64, t), f"{tag} layer {l}: an earlier trial was acceptable")
                    trials_all[l].append(len(X))
                    tot_n += len(ctrs_n)
                    tot_d += len(ctrs_d)
                det_n, det_d = rn["compressions"] - tot_n, rd["compressions"] - tot_d
                check(det_n == det_d, f"{tag}: sign blocks less trials: N {det_n}, ours {det_d}")
                check(det_d > SIGN_DET_COMPS, f"{tag}: {det_d} <= SIGN_DET_COMPS")
                # 4. the wire against N's
                mN, mD = sigN[2025:2603], sig[2025:2603]
                for jj, (o, wd) in slots.items():
                    if jj in carried:
                        sft = 15 - N_P[carried[jj]]
                        check(bits(mD, o, wd - sft) == bits(mN, o + sft, wd - sft),
                              f"{tag}: carried Merkle slot {jj} is not N's shifted by {sft}")
                    else:
                        check(bits(mD, o, wd) == bits(mN, o, wd), f"{tag}: Merkle slot {jj} differs from N's")
                eq = sum(sig[15 * i:15 * i + 15] == sigN[15 * i:15 * i + 15] for i in range(135))
                check(eq >= 50, f"{tag}: only {eq} of 135 chain fields equal to N's")
                # 5. the verifier's digests are the signer's last trials
                vt = [(n, inp, ans) for pc, n, inp, ans in read_log(work / "vlog") if pc == VERIFY_DIGEST_PC]
                check(len(vt) == 4, f"{tag}: {len(vt)} verifier digest requests")
                check(sum(blocks_of(n) for _, n, _, _ in read_log(work / "vlog")) == vr["compressions"],
                      f"{tag}: the verify log's blocks do not add up to the run's")
                for l in range(4):
                    check(vt[l][1] == td[l][-1][1] and vt[l][2] == td[l][-1][2],
                          f"{tag} layer {l}: the verifier's digest request is not the signer's winner")
                rep["runs"].append(dict(k=k, j=j, sign_blocks=rd["compressions"], sign_blocks_N=rn["compressions"],
                                        salt_walk=det_d - SIGN_DET_COMPS, trials=[len(td[l]) for l in range(4)],
                                        verify_cycles=vr["cycles"], verify_cycles_N=vn["cycles"],
                                        chain_fields_equal=eq, sign_sp_min=hex(rd["sp_min"]),
                                        verify_sp_min=hex(vr["sp_min"])))
                out(f"{tag}: sign {rd['compressions']} blocks (N {rn['compressions']}), trials "
                    f"{[len(td[l]) for l in range(4)]}, verify {vr['compressions']} blocks {vr['cycles']} cycles "
                    f"(N {vn['compressions']} / {vn['cycles']}), {eq} chain fields equal to N's")
                sigs.append((tag, pk, msg, sig, read_log(work / "vlog")))
        # 6. negatives on our verify
        def batch(inputs, label):
            p = work / "batch.in"
            p.write_bytes(b"".join(inputs))
            rs = run(exe, "verify", vc, vd, p, "--sig-bytes", S, "--batch", len(inputs), "--max-cycles", C + 1)
            check(len(rs) == len(inputs), f"{label}: {len(rs)} results for {len(inputs)} inputs")
            return rs
        rng = random.Random(2851)
        for n, (tag, pk, msg, sig, vlog) in enumerate(sigs):
            if a.flips == "all":
                bl = list(range(8 * S)) if n == 0 else rng.sample(range(8 * S), 400)
            else:
                bl = rng.sample(range(8 * S), int(a.flips))
            for i in range(0, len(bl), 4000):
                chunk = bl[i:i + 4000]
                rs = batch([pk + msg + flip(sig, b) for b in chunk], f"flips of {tag}")
                for b, r in zip(chunk, rs):
                    check(r["status"] == "halt", f"flip {b} of {tag}: did not halt ({r['status']})")
                    check(not accepted(r), f"flip of bit {b} of {tag} (byte {b // 8}) ACCEPTED")
                    rep["neg_max_cycles"] = max(rep["neg_max_cycles"], r["cycles"])
            rep["flips"] += len(bl)
            # the canonical tail
            f0 = tail_fields(sig, PR.TAIL_AT, PR.TOP_BITS, PR.MID_BYTES)
            B = PR.SYM_RADIX ** PR.N_SYMS
            q, h, top0 = f0["syms"], f0["ctrHi"], f0["top"]
            mk = lambda top: q + B * (h + PR.CTR_HI_RADIX * top)
            cases = [("tail = 155^177 106964 2^204 (the cutoff)", PR.TAIL_LIMIT, False),
                     ("tail = the cutoff - 1", PR.TAIL_LIMIT - 1, True),
                     ("honest syms and ctrHi, topBits = 2^204", mk(1 << PR.TOP_BITS), False),
                     ("honest syms and ctrHi, topBits = 2^204 - 1", mk((1 << PR.TOP_BITS) - 1), True),
                     ("honest, leftover middle bit 2 (topBits 203) flipped", mk(top0 ^ (1 << 203)), True),
                     ("honest, topBits bit 204 set (an unused bit of the top middle byte)", mk(top0 | (1 << 204)), False)]
            rs = batch([pk + msg + set_tail(sig, v) for _, v, _ in cases], f"tails of {tag}")
            for (lb, v, past), r in zip(cases, rs):
                check(r["status"] == "halt" and not accepted(r), f"{tag} {lb}: {r}")
                check((r["compressions"] > 0) == past, f"{tag} {lb}: {r['compressions']} blocks "
                      f"({'should pass' if past else 'should stop at'} the range check)")
            rep["tails"] += len(cases)
            # forced digests: the blocks up to and including layer l's digest request in the honest run
            upto, acc = [], 0
            for pc, nb, inp, ans in vlog:
                acc += blocks_of(nb)
                if pc == VERIFY_DIGEST_PC:
                    upto.append(acc)
            (work / "vin").write_bytes(pk + msg + sig)
            for l in range(4):
                sh = D.LAYERS[l]
                for X, valid in ((0, False), (sh.T * sh.C + 1, False), (1, True), (sh.T * sh.C, True)):
                    hexa = U.answer_for(random.Random(X + l), X).hex()
                    r = run(exe, "verify", vc, vd, work / "vin", "--sig-bytes", S, "--max-cycles", C + 1,
                            "--poke", dec_entry, l + 1, 0x1040, hexa)[0]
                    check(r["status"] == "halt" and not accepted(r), f"{tag} forced X = {X} at layer {l}: {r}")
                    if not valid:
                        check(r["compressions"] == upto[l], f"{tag} forced invalid X = {X} at layer {l}: "
                              f"{r['compressions']} blocks, expected {upto[l]} (stop after the digest)")
                    else:
                        check(r["compressions"] > upto[l], f"{tag} forced valid X = {X} at layer {l}: stopped at the decoder")
                    rep["neg_max_cycles"] = max(rep["neg_max_cycles"], r["cycles"])
                    rep["forced"] += 1
            if n == 0 or a.flips != "all":
                out(f"{tag}: {len(bl)} flips, {len(cases)} tails, 16 forced digests rejected")
        # trials against 1 / p (information only)
        for l in range(4):
            sh = D.LAYERS[l]
            p = 8 * (((2 ** 128 - 1) // 5) * sh.C + 2 ** (125 - sh.P)) / 2 ** 256
            m = sum(trials_all[l]) / len(trials_all[l])
            z = (m - 1 / p) / (math.sqrt((1 - p) / p ** 2) / math.sqrt(len(trials_all[l])))
            out(f"layer {l}: mean trials {m:,.0f}, expected {1 / p:,.0f} (z = {z:+.2f})")
        out(f"worst honest verify: {rep['verify_max_cycles']} cycles (C = {C}); worst rejected run "
            f"{rep['neg_max_cycles']}; {rep['flips']} flips, {rep['tails']} tails, {rep['forced']} forced; "
            f"{time.time() - t0:.0f} s")
        if a.json:
            Path(a.json).write_text(json.dumps(rep, indent=1) + "\n")
        print("ALL P851 TESTS PASSED")
        return 0
    except TestFailure as e:
        if a.json:
            Path(a.json).write_text(json.dumps(dict(rep, failure=str(e)), indent=1) + "\n")
        print(f"P851 TEST FAILED: {e}")
        return 1


if __name__ == "__main__":
    sys.exit(main())
