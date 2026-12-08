"""p852 step 4: end-to-end test of the 2,852-byte dense images (build/f5d_*) against N's own images (images/f5_*).

    python3 -B test_p852.py [--keys 3] [--msgs 3] [--flips all|N] [--work DIR] [--sign-code F] [--verify-code F]
                            [--sign-data F] [--verify-data F] [--quiet] [--no-unit]

Our Python reference verifier (f5dformat.py) is last night's, on the 2,871 leader's wire; N's wire differs (135
chains, the gate carry). So this test checks the dense images AGAINST N'S IMAGES on the same keys and messages, and
against dense_ref.py for every digest the signer looks at:

1. unit_dense.py on the verify image (5,140 synthetic answers against dense_ref.py).
2. Per key k and message j (the keys and messages of last night's tests): keygen halts 0 with exactly 355,071
   blocks; N's sign and ours halt 0; N's verify accepts N's signature with 2,341 blocks; our verify accepts ours with
   exactly 2,339 blocks and at most C = 570,400 cycles (run with --max-cycles C + 1).
3. Every WOTS digest request of both signers is logged (the request frame names layer and counter). Per layer: our
   trials are counters 0..ctr with ctr the counter in our tail; every trial before the last is rejected by
   dense_ref for the target = the last trial's label, the last accepted; N's trials likewise match N's tail; for
   every counter both signers tried, the request and the answer are the same bytes (same child roots, same frames).
   Sign blocks: ours minus our trials = N's minus N's trials = SIGN_DET_COMPS + the salt walk's trials (>= 1).
4. Our tail decodes (params.TOP_FIELDS, quint 177 = ctr2 >> 20) to the logged counters and to N's salt. The Merkle
   region: every uncarried slot and slot 41 equal to N's bits; each carried slot equal to N's shifted by 15 - P_N.
   The chain region: at least the 50 non-WOTS fields equal to N's.
5. Our verifier's four digest requests are the signer's last trials, byte for byte; each decodes (dense_ref) to a
   valid word.
6. Negatives on our verify: every single-bit flip of signature 0 (22,816; --flips N samples N for the others),
   all rejected, halting, within C; the canonical tail at the cutoff (tail = 5^178 2^225 and top = 2^225: rejected
   before any hash; tail = cutoff - 1 and top = 2^225 - 1: past the range check); forced digests at each layer
   (X = 0 and T C + 1: rejected right after that layer's digest request; X = 1 and T C: valid words with the
   wrong digits, rejected).
Last line ALL P852 TESTS PASSED, or P852 TEST FAILED: <first failure>.
"""
from pathlib import Path
import argparse, hashlib, json, math, random, subprocess, sys, time

import dense_ref as D
import params as PR
import unit_dense as U

HERE = Path(__file__).resolve().parent
IMG, BUILD = HERE / "images", HERE / "build"
WORK_DEFAULT = Path("./work/p852-asm")
S, S_N = PR.SIG_BYTES, 2854
C = PR.CLAIM_C
VERIFY_COMPS, VERIFY_COMPS_N = PR.VERIFY_BLOCK_CAP, 2341
KEYGEN_COMPS, SIGN_DET_COMPS = 355071, 3462630                # N's Spec.lean
SIGN_DIGEST_PCS = (0x2520, 0x2908)                             # ht_sign's and gc_l3's digest HASH (N's addresses)
VERIFY_DIGEST_PC = 0x2014                                      # ht_verify's digest HASH
PACK_CTR_PC, CTR3_ADDR = 0x18E4, 0x10D8                         # pack_sig's counter loads (word 569); ctr3 in CTRS
N_TOP = [("remMid", 3), ("salt", 129), ("ctr0", 23), ("ctr1", 23), ("ctr2Lo", 20), ("ctr3", 22)]
N_TAIL_AT, N_QUINTS, N_P = 2774, 178, [13, 13, 12, 11]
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


def tail_fields(sig, at, nq, fields):
    t = int.from_bytes(sig[at:at + 80], "little")
    q, top = t % 5 ** nq, t // 5 ** nq
    f, o = {}, 0
    for name, wd in fields:
        f[name] = (top >> o) & ((1 << wd) - 1)
        o += wd
    f["ctr2"] = f["ctr2Lo"] + ((q // 5 ** (nq - 1)) << 20)
    f["top"], f["quints"] = top, q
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
    return sig[:PR.TAIL_AT] + v.to_bytes(80, "little") + sig[PR.TAIL_AT + 80:]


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
                fN = tail_fields(sigN, N_TAIL_AT, N_QUINTS, N_TOP)
                fD = tail_fields(sig, PR.TAIL_AT, PR.N_QUINTS, PR.TOP_FIELDS)
                check(fN["salt"] == fD["salt"], f"{tag}: salt differs from N's")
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
        rng = random.Random(2852)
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
            q = int.from_bytes(sig[PR.TAIL_AT:PR.TAIL_AT + 80], "little") % 5 ** PR.N_QUINTS
            top0 = int.from_bytes(sig[PR.TAIL_AT:PR.TAIL_AT + 80], "little") // 5 ** PR.N_QUINTS
            check(top0 >> (PR.TOP_BITS - 1) == 0, f"{tag}: honest top bit 224 set")
            cases = [("tail = 5^178 2^225", PR.TAIL_LIMIT, False), ("tail = 5^178 2^225 - 1", PR.TAIL_LIMIT - 1, True),
                     ("honest top with bit 224 set (ctr3 + 2^21)", q + 5 ** PR.N_QUINTS * (top0 | 1 << (PR.TOP_BITS - 1)), True),
                     ("honest quints, top = 2^225", q + 5 ** PR.N_QUINTS * (1 << PR.TOP_BITS), False),
                     ("honest quints, top = 2^225 - 1", q + 5 ** PR.N_QUINTS * ((1 << PR.TOP_BITS) - 1), True)]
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
        # 7. top bit 224 (ctr3 >= 2^21), which no honest run reaches (the counters stay far below their caps): our
        # signer with ctr3 = 2^22 - 1 poked at pack_sig's counter loads, then our verifier on that signature
        tag, pk, msg, sig, vlog = sigs[0]
        (work / "skmsg").write_bytes(hashlib.sha256(b"f5 test key 0").digest() + msg)
        big = (1 << 22) - 1
        rp = run(exe, "sign", sc, sd, work / "skmsg", "--out", work / "sigP", S,
                 "--poke", PACK_CTR_PC, 1, CTR3_ADDR, big.to_bytes(8, "little").hex())[0]
        check(accepted(rp), f"sign with ctr3 poked: {rp}")
        sigP = (work / "sigP").read_bytes()
        fP, f0 = tail_fields(sigP, PR.TAIL_AT, PR.N_QUINTS, PR.TOP_FIELDS), tail_fields(sig, PR.TAIL_AT, PR.N_QUINTS, PR.TOP_FIELDS)
        check(fP["ctr3"] == big, f"pack: ctr3 = 2^22 - 1 packed as {fP['ctr3']:#x}")
        check(all(fP[x] == f0[x] for x in ("remMid", "salt", "ctr0", "ctr1", "ctr2Lo", "quints")) and
              sigP[:PR.TAIL_AT] == sig[:PR.TAIL_AT], "pack: ctr3 = 2^22 - 1 changed another field")
        (work / "vinP").write_bytes(pk + msg + sigP)
        vp = run(exe, "verify", vc, vd, work / "vinP", "--sig-bytes", S, "--max-cycles", C + 1,
                 "--log-hash", VERIFY_DIGEST_PC, VERIFY_DIGEST_PC + 4, work / "vlogP")[0]
        check(vp["status"] == "halt" and not accepted(vp), f"verify with ctr3 = 2^22 - 1: {vp}")
        rq = [inp for _, _, inp, _ in read_log(work / "vlogP")]
        hq = [inp for pc, _, inp, _ in vlog if pc == VERIFY_DIGEST_PC]
        check(len(rq) == 4 and rq[:3] == hq[:3], "verify with ctr3 = 2^22 - 1: layers 0..2 not the honest requests")
        check((int.from_bytes(rq[3][:8], "little") >> 24) & 0xFFFFFF == big and rq[3][8:] == hq[3][8:],
              f"unpack: ctr3 read as {(int.from_bytes(rq[3][:8], 'little') >> 24) & 0xFFFFFF:#x}, not 2^22 - 1")
        out(f"top bit 224: ctr3 = 2^22 - 1 packed into limb 7 and read back by the verifier's layer-3 request")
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
        print("ALL P852 TESTS PASSED")
        return 0
    except TestFailure as e:
        if a.json:
            Path(a.json).write_text(json.dumps(dict(rep, failure=str(e)), indent=1) + "\n")
        print(f"P852 TEST FAILED: {e}")
        return 1


if __name__ == "__main__":
    sys.exit(main())
