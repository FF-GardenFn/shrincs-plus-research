"""E5: end-to-end test of the 2,870-byte dense images (build/f5d_*) in f5run.

    python3 -B test_f5d.py [--keys 3] [--msgs 3] [--sweep 12] [--code-dir DIR] [--sign-dir DIR] [--vdata PATH]
                           [--reuse] [--quiet] [--no-unit]

1. The decoder alone (unit_dense.py): 5,140 synthetic answers against dense_ref.py, per layer cycle maxima.
2. For key k (SHA-256("f5 test key k"), the keys of test_f5.py) and message j (SHA-256("f5 test message k/j")):
   keygen (the leader's image) halts 0 with exactly 355,071 blocks; sign halts 0 and writes 2,870 bytes that
   decode and re-encode under f5dformat; the signer's blocks are exactly SIGN_DET_COMPS 3,403,900 + the salt walk's
   trials + the four digest searches' trials (recomputed from the signature and the key); verify accepts with exactly
   2,349 blocks and at most C = 574,000 cycles.
3. Every verify run is audited against f5dformat.ref_verify (verdict, exact blocks, every layer digest request; the
   BGS root from the machine's first digest request), runs with --max-cycles C + 1 and must halt.
4. Per signature 34 altered signatures (24 single-bit flips over every field kind and the four regions, 6 field
   edits re-encoded canonically, 4 tails at the cutoff: 5^179 2^223, 5^179 2^223 - 1, the honest quints with
   top = 2^223 and with top = 2^223 - 1) and 4 forced answers through the interpreter's hook (--poke on HOUT at the
   decoder's entry: X = 0, T C + 1, 1, T C at chosen layers), all rejected at the reference's stopping point; then a
   decoder sweep (each layer's counter + 1..N with an honest prefix).
5. Trials per layer against the expected 1 / p (p the exact acceptance probability of a trial): printed with a z score.
Last line ALL F5D TESTS PASSED, or F5D TEST FAILED: <first failure>.
"""
from pathlib import Path
import argparse, hashlib, json, math, random, sys, time

import dense_ref as D
import f5dformat as G
import f5format as F
import test_f5 as T5
import unit_dense as U

HERE = Path(__file__).resolve().parent
IMG, BUILD = HERE / "images", HERE / "build"
S = 2870
C = 574000
RULE_BLOCKS = 4121 * S // 5024          # 2,354
SIGN_DET_COMPS = 3403900
check, TestFailure, accepted, run = T5.check, T5.TestFailure, T5.accepted, T5.run


def entry_pc():
    lab = json.loads((IMG / "labels.json").read_text())["labels"]
    return lab["verify"]["wots_eval_digest"], lab["verify"]["ht_verify"] + 4 * 61


def salt_trials(sk, msg, salt):
    """The salt walk's trial count: the folded salt's low word XOR the base salt's, plus one."""
    base = int.from_bytes(F.H(F.words_bytes([2, 0, int.from_bytes(sk[16:24], "little"),
                                               int.from_bytes(sk[24:32], "little")]) + msg), "little") % (1 << 129)
    check(salt >> 64 == base >> 64, "salt: the walk only changes the low word")
    return ((salt ^ base) & ((1 << 64) - 1)) + 1


def audit(exe, vcode, vdata, work, pk, msg, sig, label, digest_pc, entry, force=None):
    (work / "dvin1").write_bytes(pk + msg + sig)
    lg = work / "ddigest.log"
    extra = []
    if force:
        for l, X in force.items():
            hexa = U.answer_for(random.Random(X), X).hex()
            extra += ["--poke", entry, l + 1, 0x1040, hexa]
    x = run(exe, "verify", vcode, vdata, work / "dvin1", "--sig-bytes", S, "--log-hash", digest_pc, digest_pc + 4, lg,
            "--max-cycles", C + 1, *extra)[0]
    logs = [bytes.fromhex(line.split()[2]) for line in lg.read_text().splitlines()]
    rbgs = logs[0][16:48] if logs else bytes(32)
    fw = {l: (X & ((1 << 64) - 1), X >> 64) for l, X in (force or {}).items()}
    acc, blocks, reason, reqs = G.ref_verify(pk, msg, sig, rbgs, fw)
    check(x["status"] == "halt", f"{label}: the run did not halt ({x['status']}, {x['cycles']} cycles)")
    check(accepted(x) == acc, f"{label}: verdict {'accept' if accepted(x) else 'reject'}, reference {reason}")
    check(x["compressions"] == blocks, f"{label}: {x['compressions']} blocks, reference {blocks} ({reason})")
    check(logs == reqs, f"{label}: layer digest requests differ from the reference ({len(logs)} vs {len(reqs)})")
    check(x["cycles"] <= C and x["compressions"] <= RULE_BLOCKS, f"{label}: over a ceiling")
    return x, reason


def altered(sig, k):
    """34 altered signatures of one honest signature: (label, bytes)."""
    s = G.decode(sig)
    out = []
    chain_nodes = [0, 7, 20, 45, 49 + k % 23, 72 + k % 22, 94 + k % 21, 135]
    for n, i in enumerate(chain_nodes):
        b = (5 + 37 * n + 3 * k) % 120
        out.append((f"flip chain {F.chain_field(i)} bit {b}", 120 * i + b))
    for j, b in ((1, 3 + k), (20, 70 + k), (40, 111 - k)):
        lb, lw = G.MERKLE_LAYOUT[j][:2]
        out.append((f"flip merkle {F.merkle_field(j)} lo bit {b % lw}", G.MERKLE_BITS + lb + b % lw))
    for n in (0, 1):
        j = G.CARRIED_SLOTS[(k + n) % 4]
        lb = G.MERKLE_LAYOUT[j][0]
        b = (7 * k + 41 * n) % 96
        out.append((f"flip carried {F.merkle_field(j)} transmitted bit {b}", G.MERKLE_BITS + lb + b))
    out.append(("flip mid of chain 60", G.MID_BITS + 6 * 60 + k % 6))
    mb, mw = G.MERKLE_LAYOUT[10][2:]
    out.append(("flip mid of merkle 10", G.MID_BITS + 816 + mb + k % mw))
    j = G.CARRIED_SLOTS[(k + 2) % 4]
    mb, mw = G.MERKLE_LAYOUT[j][2:]
    out.append((f"flip mid of carried {F.merkle_field(j)}", G.MID_BITS + 816 + mb + (k + 3) % mw))
    for b in (0, 7 + k, 200, 415, 416, 520, 600, 638):
        out.append((f"flip tail bit {b}", G.TAIL_BITS + b))
    res = [(lab, F.flip(sig, bit)) for lab, bit in out]
    l1, l2 = k % 4, (k + 1) % 4
    t = G.decode(sig); t.ctr[l1] = (t.ctr[l1] + 1) % F.LAYERS[l1]["cap"]; res.append((f"ctr{l1} + 1", G.encode(t)))
    t = G.decode(sig); p = F.LAYERS[l2]
    t.ctr[l2] = (t.ctr[l2] + (4 << 20 if l2 == 2 else 1 << (p["cbits"] - 1))) % p["cap"]
    res.append((f"ctr{l2} top bit / base-5 digit", G.encode(t)))
    t = G.decode(sig); t.salt ^= 1 << ((5 * k) % 129); res.append((f"salt bit {(5 * k) % 129}", G.encode(t)))
    t = G.decode(sig); n0 = t.chain[60 + k]; t.chain[60 + k] = (n0[0], n0[1], (n0[2] + 1) % 5)
    res.append((f"quint of chain {60 + k} + 1", G.encode(t)))
    t = G.decode(sig); n0 = t.merkle[20]; t.merkle[20] = (n0[0], n0[1], (n0[2] + 2) % 5)
    res.append(("quint of merkle 20 + 2", G.encode(t)))
    j = G.CARRIED_SLOTS[(k + 3) % 4]; l = (k + 3) % 4
    t = G.decode(sig); n0 = t.merkle[j]; t.merkle[j] = (n0[0] ^ (1 << G.DP[l]), n0[1], n0[2])
    res.append((f"carried {F.merkle_field(j)} lowest transmitted bit (P = {G.DP[l]})", G.encode(t)))
    q = s.extra["tail"] % 5 ** 179
    for lab, v, ok in (("tail = 5^179 2^223 (the cutoff)", G.TAIL_LIMIT, False),
                       ("tail = 5^179 2^223 - 1 (legal)", G.TAIL_LIMIT - 1, True),
                       ("honest quints, top = 2^223", q + 5 ** 179 * (1 << 223), False),
                       ("honest quints, top = 2^223 - 1 (legal)", q + 5 ** 179 * ((1 << 223) - 1), True)):
        check(G.decode(G.set_tail(sig, v)).valid == ok, f"reference: {lab}")
        res.append((lab, G.set_tail(sig, v)))
    check(len(res) == 34, f"{len(res)} altered signatures")
    for lab, b in res:
        check(b != sig and len(b) == S, f"altered {lab} equals the signature")
    return res


def acceptance_p(l):
    sh = D.LAYERS[l]
    q = (2 ** 128 - 1) // 5
    return 8 * (q * sh.C + 2 ** (125 - sh.P)) / 2 ** 256      # a target below T - 1 (DenseFiber count)


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--work", default=str(T5.WORK_DEFAULT))
    ap.add_argument("--keys", type=int, default=3)
    ap.add_argument("--msgs", type=int, default=3)
    ap.add_argument("--sweep", type=int, default=12)
    ap.add_argument("--code-dir", default=None, help="take f5d_verify.code from DIR")
    ap.add_argument("--sign-dir", default=None, help="take f5d_sign.code from DIR")
    ap.add_argument("--vdata", default=None, help="the verify image's data (default build/f5d_verify.data)")
    ap.add_argument("--reuse", action="store_true")
    ap.add_argument("--quiet", action="store_true")
    ap.add_argument("--no-unit", action="store_true")
    a = ap.parse_args(argv)
    work = Path(a.work)
    t0 = time.time()
    exe = T5.compile_runner(work)
    vcode = (Path(a.code_dir) if a.code_dir else BUILD) / "f5d_verify.code"
    scode = (Path(a.sign_dir) if a.sign_dir else BUILD) / "f5d_sign.code"
    vdata = Path(a.vdata) if a.vdata else BUILD / "f5d_verify.data"
    sdata = BUILD / "f5d_sign.data"
    kcode, kdata = BUILD / "f5d_keygen.code", BUILD / "f5d_keygen.data"
    img_id = hashlib.sha256(kcode.read_bytes() + scode.read_bytes() + sdata.read_bytes()).hexdigest()
    cache_p = work / "cache_f5d.json"
    cache = json.loads(cache_p.read_text()) if a.reuse and cache_p.exists() else {}
    if cache.get("img") != img_id or cache.get("shape") != [a.keys, a.msgs]:
        cache = {}
    rep = dict(runs=[], altered=0, forced=0, neg_max_blocks=0, neg_max_cycles=0, stops={}, sweep_runs=0, sweep_reasons={},
               verify_max_cycles=0)
    out = (lambda *x: None) if a.quiet else print
    try:
        if not a.no_unit:
            try:
                stats, nvec = U.run_unit(work, vcode, data=vdata)
            except U.UnitFailure as e:
                raise TestFailure(f"decoder unit test: {e}")
            rep["unit"] = {l: dict(vectors=s["n"], valid=s["valid"], max_cycles_valid=s["max_valid"],
                                   max_cycles_rejected=s["max_invalid"]) for l, s in stats.items()}
        entry, digest_pc = entry_pc()
        runs = cache.get("runs")
        if runs is None:
            runs = []
            for k in range(a.keys):
                sk = hashlib.sha256(b"f5 test key %d" % k).digest()
                (work / "sk").write_bytes(sk)
                kg = run(exe, "keygen", kcode, kdata, work / "sk", "--out", work / "pk", 16)[0]
                check(accepted(kg) and kg["compressions"] == T5.KEYGEN_COMPS, f"keygen {k}: {kg}")
                pk = (work / "pk").read_bytes()
                for j in range(a.msgs):
                    msg = hashlib.sha256(b"f5 test message %d/%d" % (k, j)).digest()
                    (work / "skmsg").write_bytes(sk + msg)
                    ts = time.time()
                    sg = run(exe, "sign", scode, sdata, work / "skmsg", "--out", work / "dsig", S)[0]
                    dt = time.time() - ts
                    check(accepted(sg), f"sign {k}/{j} failed: {sg}")
                    sig = (work / "dsig").read_bytes()
                    runs.append(dict(k=k, j=j, sk=sk.hex(), pk=pk.hex(), msg=msg.hex(), sig=sig.hex(),
                                     keygen_blocks=kg["compressions"], sign_blocks=sg["compressions"],
                                     sign_cycles=sg["cycles"], sign_seconds=round(dt, 2)))
            cache = dict(img=img_id, shape=[a.keys, a.msgs], runs=runs)
            cache_p.write_text(json.dumps(cache))
        trials = [[] for _ in range(4)]
        for r in runs:
            sk, pk, msg, sig = (bytes.fromhex(r[x]) for x in ("sk", "pk", "msg", "sig"))
            check(len(sig) == S, "signature length")
            sd = G.decode(sig)
            check(sd.valid and G.encode(sd) == sig, f"reference round trip of signature {r['k']}/{r['j']}")
            walk = salt_trials(sk, msg, sd.salt)
            want = SIGN_DET_COMPS + walk + sum(c + 1 for c in sd.ctr)
            check(r["sign_blocks"] == want, f"sign blocks {r['sign_blocks']} != {SIGN_DET_COMPS} + {walk} + trials")
            for l in range(4):
                trials[l].append(sd.ctr[l] + 1)
            v, why = audit(exe, vcode, vdata, work, pk, msg, sig, f"honest {r['k']}/{r['j']}", digest_pc, entry)
            check(accepted(v) and v["compressions"] == 2349, f"honest {r['k']}/{r['j']}: {v}")
            rep["verify_max_cycles"] = max(rep["verify_max_cycles"], v["cycles"])
            r.update(verify_cycles=v["cycles"], ctr=sd.ctr, salt_trials=walk)
            kk = 3 * r["k"] + r["j"]
            cases = [(lab, b, None) for lab, b in altered(sig, kk)]
            for n, X in enumerate(("0", "TC+1", "1", "TC")):
                l = (kk + n) % 4
                sh = D.LAYERS[l]
                val = {"0": 0, "TC+1": sh.T * sh.C + 1, "1": 1, "TC": sh.T * sh.C}[X]
                cases.append((f"forced X = {X} at layer {l}", sig, {l: val}))
            for lab, b, force in cases:
                lab = f"{r['k']}/{r['j']} {lab}"
                x, why = audit(exe, vcode, vdata, work, pk, msg, b, lab, digest_pc, entry, force)
                check(not accepted(x), f"accepted: {lab}")
                rep["forced" if force else "altered"] += 1
                if x["cycles"] > rep["neg_max_cycles"]:
                    rep["neg_max_cycles_case"] = lab
                rep["neg_max_blocks"] = max(rep["neg_max_blocks"], x["compressions"])
                rep["neg_max_cycles"] = max(rep["neg_max_cycles"], x["cycles"])
                key = f"{x['compressions']} blocks: {why}"
                rep["stops"][key] = rep["stops"].get(key, 0) + 1
            for l, p in enumerate(F.LAYERS):
                for d in range(1, a.sweep + 1):
                    t = G.decode(sig)
                    t.ctr[l] = (t.ctr[l] + d) % p["cap"]
                    x, why = audit(exe, vcode, vdata, work, pk, msg, G.encode(t), f"{r['k']}/{r['j']} sweep ctr{l}+{d}",
                                   digest_pc, entry)
                    check(not accepted(x), f"sweep accepted: ctr{l} + {d}")
                    rep["sweep_runs"] += 1
                    rep["sweep_reasons"][why] = rep["sweep_reasons"].get(why, 0) + 1
                    rep["sweep_max_cycles"] = max(rep.get("sweep_max_cycles", 0), x["cycles"])
            rep["runs"].append({x: r[x] for x in ("k", "j", "keygen_blocks", "sign_blocks", "sign_cycles", "sign_seconds",
                                                  "salt_trials", "verify_cycles", "ctr")})
        zs = []
        for l in range(4):
            p = acceptance_p(l)
            n = len(trials[l])
            mean, sd = n / p, math.sqrt(n * (1 - p)) / p
            zs.append(((sum(trials[l]) - mean) / sd, sum(trials[l]) / n, 1 / p))
        rep["trials"] = [dict(layer=l, mean=round(m, 1), expected=round(e, 1), z=round(z, 2)) for l, (z, m, e) in enumerate(zs)]
        check(all(abs(z) < 6 for z, _, _ in zs), f"trials per layer far from the expected: {rep['trials']}")
    except TestFailure as e:
        print(f"F5D TEST FAILED: {e}")
        return 1
    rep["seconds"] = round(time.time() - t0, 1)
    out(json.dumps(rep, indent=1))
    if "unit" in rep:
        out("decoder alone: " + "; ".join(f"layer {l} {u['vectors']} vectors, max {u['max_cycles_valid']} cycles valid, "
                                          f"{u['max_cycles_rejected']} rejected" for l, u in rep["unit"].items()))
    for r in rep["runs"]:
        out(f"key {r['k']} msg {r['j']}: keygen {r['keygen_blocks']}; sign {r['sign_blocks']} blocks = 3,403,900 + "
            f"{r['salt_trials']} salt + {sum(c + 1 for c in r['ctr'])} digest trials, {r['sign_cycles']} cycles "
            f"({r['sign_seconds']} s); verify 2349 blocks / {r['verify_cycles']} cycles; counters {r['ctr']}")
    out("trials per layer (mean, expected 1/p, z): " + "; ".join(f"{t['layer']}: {t['mean']}, {t['expected']}, {t['z']}"
                                                                  for t in rep["trials"]))
    out(f"verify max {rep['verify_max_cycles']} cycles (C = {C}); {rep['altered']} altered + {rep['forced']} forced "
        f"rejected at the reference's points (max {rep['neg_max_blocks']} blocks, {rep['neg_max_cycles']} cycles); "
        f"sweep {rep['sweep_runs']} runs (max {rep.get('sweep_max_cycles', 0)} cycles); {rep['seconds']} s")
    print("ALL F5D TESTS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
