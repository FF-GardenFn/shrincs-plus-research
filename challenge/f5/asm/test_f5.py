"""D3: end-to-end test of the accepted leader's own images in the test interpreter (f5run).

    python3 -B test_f5.py [--work DIR] [--keys 2] [--msgs 2] [--code-dir DIR] [--reuse] [--quiet]

Compiles f5run.c into DIR (default: ./work/f5-asm/). For key k (sk = SHA-256("f5 test key k"))
and message j (SHA-256("f5 test message k/j")): keygen halts 0 with exactly 355,071 blocks (the tree's
KEYGEN_COMPS); sign halts 0 and writes 2,871 bytes; verify on (pk, msg, sig) halts 0 with exactly 2,349 blocks (the
tree's VERIFY_COMPS) and at most C = 574,200 cycles. Then 50 altered signatures per signature (200 in all), each
rejected: single-bit flips spread over the four wire regions and every field kind (BGS chain nodes, WOTS chains,
uPath0, uPath, uncarried and carried authentication nodes, their mid bits, the tail's quints, salt and counter
bits), single-field edits re-encoded canonically by f5format (each counter +1, a salt bit, a quint, the lowest
transmitted bit of each carried node), and the tail made out of range (5^179 2^224, that plus the honest quints,
2^640 - 1, the honest tail plus 5^179 2^224 when it fits). Every rejected run must stay within the rule's ceilings
(blocks <= floor(4121 * 2871 / 5024) = 2,354, cycles <= 574,200); the largest blocks and cycles seen on a rejected
input are reported.

--code-dir DIR takes f5_verify.code from DIR instead of images/ (the planted defects of plant_f5.py); --sign-dir DIR
takes the keygen and sign images (code and data) from DIR; --reuse takes
keys and signatures from DIR/cache.json when the keygen and sign images are unchanged (it skips keygen and
signing). Exit status 0 and last line ALL F5 TESTS PASSED, or a failure message.
"""
from pathlib import Path
import argparse, hashlib, json, subprocess, sys, time

import f5format as F

HERE = Path(__file__).resolve().parent
IMG = HERE / "images"
WORK_DEFAULT = Path("./work/f5-asm")
S = 2871
C = 574200
KEYGEN_COMPS = 355071
VERIFY_COMPS = 2349
RULE_BLOCKS = 4121 * S // 5024          # 2,354


class TestFailure(Exception):
    pass


def check(cond, what):
    if not cond:
        raise TestFailure(what)


def compile_runner(work):
    work.mkdir(parents=True, exist_ok=True)
    exe = work / "f5run"
    src = HERE / "f5run.c"
    if not exe.exists() or exe.stat().st_mtime < src.stat().st_mtime:
        subprocess.run(["cc", "-O2", "-Wall", "-o", str(exe), str(src)], check=True)
    return exe


def run(exe, mode, code, data, inp, *opts):
    p = subprocess.run([str(exe), mode, str(code), str(data), str(inp), *map(str, opts)], capture_output=True, text=True)
    if p.returncode:
        raise TestFailure(f"f5run {mode} exited {p.returncode}: {p.stderr.strip()}")
    return [json.loads(x) for x in p.stdout.strip().splitlines()]


def accepted(r):
    return r["status"] == "halt" and r["exit"] == 0


def negatives(sig, salt_msg_seed):
    """50 altered signatures of one honest signature: (label, bytes)."""
    out = []
    s = F.decode(sig)
    k = salt_msg_seed
    # single-bit flips: chainLo (one node of each field kind, lo64 and hi bits), merkleLo, midLo, tail
    chain_nodes = [0, 7, 20, 22, 30, 45, 47, 49 + k % 23, 72 + k % 22, 94 + k % 21, 115 + k % 20, 135]
    for n, i in enumerate(chain_nodes):
        out.append((f"flip chain {F.chain_field(i)} bit {(5 + 37 * n + k) % 120}", 120 * i + (5 + 37 * n + k) % 120))
    merkle_nodes = [(1, 3), (8, 70), (20, 111), (30, 64), (40, 1), (5, 0), (15, 95), (25, 40), (34, 77)]
    for j, b in merkle_nodes:
        lb, lw = F.MERKLE_LAYOUT[j][:2]
        out.append((f"flip merkle {F.merkle_field(j)} lo bit {b % lw}", F.MERKLE_BITS + lb + b % lw))
    for i in (3, 60 + k, 135):                                   # chain mid6 bits
        out.append((f"flip mid of {F.chain_field(i)}", F.MID_BITS + 6 * i + (i + k) % 6))
    for j in (10, 5, 15, 34):                                    # merkle mid bits (uncarried 13, carried 29 - P)
        mb, mw = F.MERKLE_LAYOUT[j][2:]
        bit = 816 + mb + (j + k) % mw
        if bit < 1368:
            out.append((f"flip mid of {F.merkle_field(j)}", F.MID_BITS + bit))
    tail_bits = [0, 7 + k, 415, 416, 600, 639]
    for b in tail_bits:
        out.append((f"flip tail bit {b}", F.TAIL_BITS + b))
    flips = [(lab, F.flip(sig, bit)) for lab, bit in out]
    # single-field edits, re-encoded canonically
    edits = []
    for l, p in enumerate(F.LAYERS):
        t = F.decode(sig)
        t.ctr[l] = (t.ctr[l] + 1) % p["cap"]
        edits.append((f"ctr{l} + 1", F.encode(t)))
        t = F.decode(sig)                                        # the counter's top bit (layer 2: its base-5 digit)
        t.ctr[l] = (t.ctr[l] + (4 << 20 if l == 2 else 1 << (p["cbits"] - 1))) % p["cap"]
        edits.append((f"ctr{l} + {'4 * 2^20' if l == 2 else '2^' + str(p['cbits'] - 1)}", F.encode(t)))
    t = F.decode(sig); t.salt ^= 1 << (k % 129); edits.append((f"salt bit {k % 129}", F.encode(t)))
    t = F.decode(sig); n0 = t.chain[60]; t.chain[60] = (n0[0], n0[1], (n0[2] + 1) % 5); edits.append(("quint of chain 60 + 1", F.encode(t)))
    t = F.decode(sig); n0 = t.merkle[20]; t.merkle[20] = (n0[0], n0[1], (n0[2] + 2) % 5); edits.append(("quint of merkle 20 + 2", F.encode(t)))
    j = [5, 15, 25, 34][k % 4]; l = k % 4
    t = F.decode(sig); n0 = t.merkle[j]; t.merkle[j] = (n0[0] ^ (1 << F.LAYERS[l]["P"]), n0[1], n0[2])
    edits.append((f"carried {F.merkle_field(j)} bit P", F.encode(t)))
    # the tail out of range
    tail = s.extra["tail"]
    oor = [("tail = 5^179 2^224", F.TAIL_LIMIT), ("tail top = 2^224, honest quints", F.TAIL_LIMIT + tail % 5 ** 179),
           ("tail = 2^640 - 1", (1 << 640) - 1)]
    top = tail // 5 ** 179
    oor.append(("tail top = 2^224 + (top mod 2^222)", tail % 5 ** 179 + 5 ** 179 * ((1 << 224) + top % (1 << 222))))
    rng = [(lab, F.set_tail(sig, v)) for lab, v in oor]
    for lab, v in oor:
        check(not F.decode(F.set_tail(sig, v)).valid, f"reference: {lab} should be out of range")
    allneg = flips + edits + rng
    check(len(allneg) == 50, f"{len(allneg)} negatives per signature, expected 50")
    for lab, b in allneg:
        check(b != sig and len(b) == S, f"negative {lab} equals the signature")
    return allneg


def digest_ecall_pc():
    """The layer digest HASH in ht_verify (61 words after its label), checked by its text in the leader's image."""
    import rv
    lab = json.loads((IMG / "labels.json").read_text())
    pc = lab["labels"]["verify"]["ht_verify"] + 4 * 61
    code = (IMG / "f5_verify.code").read_bytes()
    check(rv.text(int.from_bytes(code[pc - 0x1000:pc - 0x1000 + 4], "little"), pc) == "ecall", "digest ecall pc")
    return pc


def audit(exe, vcode, vdata, work, pk, msg, sig, label, pc):
    """One verify run held to the reference: verdict, exact blocks, every layer digest request, no fault."""
    (work / "vin1").write_bytes(pk + msg + sig)
    lg = work / "digest.log"
    x = run(exe, "verify", vcode, vdata, work / "vin1", "--log-hash", pc, pc + 4, lg, "--max-cycles", C + 1)[0]
    logs = [bytes.fromhex(line.split()[2]) for line in lg.read_text().splitlines()]
    rbgs = logs[0][16:48] if logs else bytes(32)
    acc, blocks, reason, reqs = F.ref_verify(pk, msg, sig, rbgs)
    check(x["status"] == "halt", f"{label}: the run did not halt ({x['status']}, {x['cycles']} cycles)")
    check(accepted(x) == acc, f"{label}: verdict {'accept' if accepted(x) else 'reject'}, reference {reason}")
    check(x["compressions"] == blocks, f"{label}: {x['compressions']} blocks, reference {blocks} ({reason})")
    check(logs == reqs, f"{label}: layer digest requests differ from the reference ({len(logs)} vs {len(reqs)})")
    check(x["cycles"] <= C and x["compressions"] <= RULE_BLOCKS, f"{label}: over a ceiling")
    return x, reason


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--work", default=str(WORK_DEFAULT))
    ap.add_argument("--keys", type=int, default=2)
    ap.add_argument("--msgs", type=int, default=2)
    ap.add_argument("--sweep", type=int, default=48, help="counter values per layer and signature in the decoder sweep")
    ap.add_argument("--code-dir", default=None)
    ap.add_argument("--sign-dir", default=None, help="take f5_{keygen,sign}.{code,data} from this directory")
    ap.add_argument("--reuse", action="store_true")
    ap.add_argument("--quiet", action="store_true")
    a = ap.parse_args(argv)
    work = Path(a.work)
    t0 = time.time()
    exe = compile_runner(work)
    vcode = (Path(a.code_dir) if a.code_dir else IMG) / "f5_verify.code"
    vdata = IMG / "f5_verify.data"
    sdir = Path(a.sign_dir) if a.sign_dir else IMG
    img_id = hashlib.sha256((sdir / "f5_keygen.code").read_bytes() + (sdir / "f5_sign.code").read_bytes()
                            + (sdir / "f5_sign.data").read_bytes()).hexdigest()
    cache_p = work / "cache.json"
    cache = json.loads(cache_p.read_text()) if a.reuse and cache_p.exists() else {}
    if cache.get("img") != img_id or cache.get("shape") != [a.keys, a.msgs]:
        cache = {}
    rep = dict(runs=[], negatives=0, rejected=0, neg_max_blocks=0, neg_max_cycles=0, stops={}, sweep_runs=0,
               sweep_reasons={})
    out = (lambda *x: None) if a.quiet else print
    try:
        pc = digest_ecall_pc()
        runs = cache.get("runs")
        if runs is None:
            runs = []
            for k in range(a.keys):
                sk = hashlib.sha256(b"f5 test key %d" % k).digest()
                (work / "sk").write_bytes(sk)
                kg = run(exe, "keygen", sdir / "f5_keygen.code", sdir / "f5_keygen.data", work / "sk", "--out", work / "pk", 16)[0]
                check(accepted(kg), f"keygen {k} failed: {kg}")
                check(kg["compressions"] == KEYGEN_COMPS, f"keygen blocks {kg['compressions']} != {KEYGEN_COMPS}")
                pk = (work / "pk").read_bytes()
                for j in range(a.msgs):
                    msg = hashlib.sha256(b"f5 test message %d/%d" % (k, j)).digest()
                    (work / "skmsg").write_bytes(sk + msg)
                    ts = time.time()
                    sg = run(exe, "sign", sdir / "f5_sign.code", sdir / "f5_sign.data", work / "skmsg", "--out", work / "sig", S)[0]
                    dt = time.time() - ts
                    check(accepted(sg), f"sign {k}/{j} failed: {sg}")
                    sig = (work / "sig").read_bytes()
                    check(len(sig) == S, "signature length")
                    runs.append(dict(k=k, j=j, sk=sk.hex(), pk=pk.hex(), msg=msg.hex(), sig=sig.hex(),
                                     keygen_blocks=kg["compressions"], keygen_cycles=kg["cycles"],
                                     sign_blocks=sg["compressions"], sign_cycles=sg["cycles"], sign_calls=sg["calls"],
                                     sign_seconds=round(dt, 2)))
            cache = dict(img=img_id, shape=[a.keys, a.msgs], runs=runs)
            cache_p.write_text(json.dumps(cache))
        for r in runs:
            pk, msg, sig = bytes.fromhex(r["pk"]), bytes.fromhex(r["msg"]), bytes.fromhex(r["sig"])
            sd = F.decode(sig)
            check(sd.valid and F.encode(sd) == sig, "reference round trip of the signature")
            v, why = audit(exe, vcode, vdata, work, pk, msg, sig, f"honest {r['k']}/{r['j']}", pc)
            check(accepted(v), f"verify rejected the honest signature {r['k']}/{r['j']}: {v}")
            check(v["compressions"] == VERIFY_COMPS, f"verify blocks {v['compressions']} != {VERIFY_COMPS}")
            r.update(verify_blocks=v["compressions"], verify_cycles=v["cycles"], ctr=sd.ctr)
            for lab, b in negatives(sig, 3 * r["k"] + r["j"]):
                lab = f"{r['k']}/{r['j']} {lab}"
                x, why = audit(exe, vcode, vdata, work, pk, msg, b, lab, pc)
                rep["negatives"] += 1
                check(not accepted(x), f"altered signature accepted ({lab})")
                rep["rejected"] += 1
                if x["cycles"] > rep["neg_max_cycles"]:
                    rep["neg_max_cycles_case"] = lab
                rep["neg_max_blocks"] = max(rep["neg_max_blocks"], x["compressions"])
                rep["neg_max_cycles"] = max(rep["neg_max_cycles"], x["cycles"])
                key = f"{x['compressions']} blocks: {why}"
                rep["stops"][key] = rep["stops"].get(key, 0) + 1
            for l, p in enumerate(F.LAYERS):            # decoder sweep: fresh digests at layer l, honest prefix
                for d in range(1, a.sweep + 1):
                    t = F.decode(sig)
                    t.ctr[l] = (t.ctr[l] + d) % p["cap"]
                    x, why = audit(exe, vcode, vdata, work, pk, msg, F.encode(t), f"{r['k']}/{r['j']} sweep ctr{l} + {d}", pc)
                    check(not accepted(x), f"sweep: altered counter accepted ({r['k']}/{r['j']} ctr{l} + {d})")
                    rep["sweep_runs"] += 1
                    rep["sweep_max_cycles"] = max(rep.get("sweep_max_cycles", 0), x["cycles"])
                    rep["sweep_max_blocks"] = max(rep.get("sweep_max_blocks", 0), x["compressions"])
                    rep["sweep_reasons"][why] = rep["sweep_reasons"].get(why, 0) + 1
            rep["runs"].append({k2: r[k2] for k2 in ("k", "j", "keygen_blocks", "sign_blocks", "sign_cycles",
                                                      "sign_seconds", "verify_blocks", "verify_cycles", "ctr")})
    except TestFailure as e:
        print(f"F5 TEST FAILED: {e}")
        return 1
    rep["seconds"] = round(time.time() - t0, 1)
    out(json.dumps(rep, indent=1))
    for r in rep["runs"]:
        out(f"key {r['k']} msg {r['j']}: keygen {r['keygen_blocks']} blocks; sign {r['sign_blocks']} blocks / "
            f"{r['sign_cycles']} cycles ({r['sign_seconds']} s); verify {r['verify_blocks']} blocks / "
            f"{r['verify_cycles']} cycles; counters {r['ctr']}")
    out(f"{rep['rejected']}/{rep['negatives']} altered signatures rejected, each at the reference's stopping point; "
        f"largest on a rejected input: {rep['neg_max_blocks']} blocks, {rep['neg_max_cycles']} cycles "
        f"({rep['neg_max_cycles_case']}); decoder sweep {rep['sweep_runs']} runs, all rejected at the reference's point, "
        f"largest {rep['sweep_max_blocks']} blocks, {rep['sweep_max_cycles']} cycles; {rep['seconds']} s")
    print("ALL F5 TESTS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
