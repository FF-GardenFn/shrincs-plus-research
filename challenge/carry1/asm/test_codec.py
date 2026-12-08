"""Carry1 stage 3: unit tests of the codec pieces of the new images, in isolation, on synthetic values (run build.py
first).

    python3 -B test_codec.py [--work DIR]

Four units, each the real image's code with a short driver written over its first words (the driver calls the
routine and halts, or jumps into the flow and is stopped by `--stop-pc`); memory is preloaded with `--load`:
  A. the signer's counter store (sign words 283..291, entered at `sign_hwots_ok` with gp = l, s0 = c, a1 = step1Idx,
     stopped at word 292): CTRS[1 + l] = c in full, CTRS[6] = step1Idx, for every layer and c in {0, 1, 402716,
     402717, 402718, htMaxCtr - 1} and two random values above 402,717.
  B. `pack_sig` (sign): synthetic NARR (every node kind at 0, at its maximum and random; node 179 from its pieces:
     gate 0 / 0xffff / random, raw r 0 / 2^42 - 1 / random, q = 0, q = 69 * 2^63 - 1 (sq 63), q = T0 T1 T2 T3 - 1 (sq 0,
     every digit at its maximum), q = 63 T0 T1 T2 T3 (sq 63, digits 0), random) and synthetic counters (0, htMaxCtr - 1,
     around 402,717, random) -> the 2,874 bytes at 80 equal `sigformat.encode(NEW, NARR, CTRS)`.
  C. `unpack_sig` (verify) on every signature of B and on rejected ones (the pad bit set; SMALL = prod R_i, the first
     value out of range: top digit 64; SMALL = 2^1189 - 1): a0 = 1 iff `sigformat.decode` is None; else NARR =
     the decoded wire nodes (node 179 = r << 16), CTRS[1..4] = the counters, HIDIG = the 179 hi digits (sq at 178),
     LIMBS zero.
  D. the verifier's splice `rsn179` (verify) on the read of node 171 (layer 3 level 0), with DIGV, HIDIG[178],
     NARR[179] = gate | r << 16 and a random NARR[171] preloaded: q = 0, 69 * 2^63 - 1, 63 T0 T1 T2 T3, random
     accepted (NARR[179] = gate | r << 16 | q << 58, and node 171's words returned); q = 69 * 2^63 (just at the
     limit), 64 T0 T1 T2 T3 - 1 (the largest digit string), random above rejected (exit 1, ver_fail); a read of node
     179 is a plain read (no check, NARR[179] unchanged).
  E. a counter at or above its radix cannot come out of unpack_sig: 604 SMALL values (uniform, below prod R_i, at
     prod - 1, prod, prod + 1, 2^1189 - 1): rejected iff SMALL >= prod R_i, else CTRS[1 + l] < htMaxCtr l.
Then seven planted defects, each must make a unit fail: the counter stored mod 402,717 (sign word 290 restored); pack
and unpack with the leader's counter radix 402,717 (their two words restored); unpack's last digit radix 69 (verify
word 1107 restored); the pad check removed; the q range check removed; node 179 written with 48 raw bits; the splice triggered on node
179 again (the stage-2 placement).
Last line: ALL CODEC TESTS PASSED (8 PLANTED DEFECTS CAUGHT).
"""
from pathlib import Path
import argparse, json, random, subprocess, time
import rv, sigformat as SF, build as B, flows as FL

HERE = Path(__file__).resolve().parent
IMG = HERE / "images"
WORK_DEFAULT = Path("./work/carry1-asm/codec")
P = SF.P_T
LIM = SF.Q_LIMIT
HTMAX = SF.HT_MAXCTR
SL, VL = B.leader_labels("SG"), B.leader_labels("VR")


def le(v, n=8):
    return v.to_bytes(n, "little")


def words_of(path):
    b = Path(path).read_bytes()
    return [int.from_bytes(b[i:i + 4], "little") for i in range(0, len(b), 4)]


def with_driver(words, driver):
    """`driver(A)` assembled at 0x1000 over the image's first words."""
    A = rv.Asm(0x1000, OWN)
    driver(A)
    A.assemble()
    ws = list(words)
    ws[:len(A.words)] = A.words
    return ws


def write(ws, data, stem):
    Path(str(stem) + ".code").write_bytes(b"".join(w.to_bytes(4, "little") for w in ws))
    Path(str(stem) + ".data").write_bytes(data)


def run(work, mode, stem, inp, *opts):
    p = subprocess.run([str(work / "c1run"), mode, str(stem) + ".code", str(stem) + ".data", str(inp), *map(str, opts)],
                       capture_output=True, text=True)
    if p.returncode:
        raise SystemExit(f"c1run failed: {p.stderr}")
    return json.loads(p.stdout.strip().splitlines()[-1])


def htp_blob():
    b = bytearray(512)
    for l in range(4):
        b[128 * l + 64:128 * l + 72] = le(HTMAX[l])
    return bytes(b)


def narr_blob(nodes):
    out = bytearray()
    for x in nodes:
        out += le(x & (2 ** 64 - 1)) + le((x >> 64) & (2 ** 64 - 1)) + le(x >> 128) + bytes(8)
    return bytes(out)


def node179(gate, r, q):
    assert gate < 1 << 16 and r < 1 << 42 and q < LIM
    return gate | r << 16 | q << 58


def digits_of_q(q):
    ds = []
    for t in SF.T:
        ds.append(q % t)
        q //= t
    return ds, q


def vectors(rng):
    """(nodes, counters) cases for unit B."""
    maxes = [(150 << 121) - 1] * 13 + [(1 << 97) - 1] + [(69 << 122) - 1] * 125 + [(69 << 121) - 1] * 41
    rand = lambda: [rng.randrange(m + 1) for m in maxes]
    qs = [0, LIM - 1, P - 1, 63 * P, rng.randrange(LIM), rng.randrange(LIM)]
    cases = []
    zero = [0] * 180
    cases.append((zero[:179] + [node179(0, 0, 0)], [0, 0, 0, 0]))
    cases.append((maxes[:179] + [node179(0xFFFF, (1 << 42) - 1, LIM - 1)], [h - 1 for h in HTMAX]))
    ctr_sets = [[402716, 402717, 402718, 1136752], [1208150, 402717, 1136752, 402718], [h - 1 for h in HTMAX],
                [0, 1, 402717, 0]]
    for i, q in enumerate(qs):
        for gate, r in ((0, 0), (0xFFFF, (1 << 42) - 1), (rng.randrange(1 << 16), rng.randrange(1 << 42))):
            ns = rand()
            ns[179] = node179(gate, r, q)
            c = ctr_sets[(i + gate) % len(ctr_sets)] if gate != 0 or i % 2 else [rng.randrange(h) for h in HTMAX]
            cases.append((ns, c))
    return cases


def unit_A(work, sign_ws, data, quiet=False):
    """The signer's counter store: returns the number of checks; raises on a mismatch."""
    n = 0
    for l in range(4):
        for c in (0, 1, 402716, 402717, 402718, HTMAX[l] - 1, 700001 + 99991 * l, HTMAX[l] - 12345):
            def drv(A):
                A("li", "gp", l)
                FL.li64(A, "s0", c)
                A("li", "a1", 5)
                A("j", "L_sign_hwots_ok")
            ws = with_driver(sign_ws, drv)
            write(ws, data, work / "uA")
            r = run(work, "sign", work / "uA", work / "zero64", "--stop-pc", hex(B.addr(292)),
                    "--dump", 0x1350, 64, work / "uA.ctrs")
            assert r["status"] == "stop", r
            ct = (work / "uA.ctrs").read_bytes()
            got = int.from_bytes(ct[8 * (l + 1):8 * (l + 2)], "little")
            assert got == c, ("counter store", l, c, got)
            assert int.from_bytes(ct[48:56], "little") == 5
            n += 1
    return n


def unit_B(work, sign_ws, data, cases):
    def drv(A):
        A("jal", "ra", "L_pack_sig")
        A("li", "t0", 1)
        A("li", "a0", 0)
        A("ecall")
    ws = with_driver(sign_ws, drv)
    write(ws, data, work / "uB")
    sigs = []
    for i, (nodes, ctr) in enumerate(cases):
        (work / "uB.narr").write_bytes(narr_blob(nodes))
        (work / "uB.ctrs").write_bytes(bytes(8) + b"".join(le(c) for c in ctr))
        r = run(work, "sign", work / "uB", work / "zero64", "--load", 0x3000, work / "uB.narr",
                "--load", 0x1350, work / "uB.ctrs", "--load", 0x2C00, work / "htp.bin",
                "--out", work / "uB.sig", SF.NEW.S)
        assert r["status"] == "halt" and r["exit"] == 0, r
        sig = (work / "uB.sig").read_bytes()
        assert sig == SF.encode(SF.NEW, nodes, ctr), ("pack differs from sigformat.encode", i, ctr)
        sigs.append(sig)
    return sigs


def unit_C(work, verify_ws, data, sigs):
    def drv(A):
        A("jal", "ra", "L_unpack_sig")
        A("sd", "a0", 8, "zero")
        A("li", "t0", 1)
        A("li", "a0", 0)
        A("ecall")
    ws = with_driver(verify_ws, drv)
    write(ws, data, work / "uC")
    n_acc = n_rej = 0
    for i, sig in enumerate(sigs):
        (work / "uC.in").write_bytes(bytes(48) + sig)
        r = run(work, "verify", work / "uC", work / "uC.in", "--sig-bytes", SF.NEW.S, "--load", 0x2C00, work / "htp.bin",
                "--dump", 0, 16, work / "uC.a0", "--dump", 0x3000, 5760, work / "uC.narr", "--dump", 0x1350, 64,
                work / "uC.ctrs", "--dump", 0x4900, 179, work / "uC.hid", "--dump", 0x4800, 152, work / "uC.limbs")
        assert r["status"] == "halt" and r["exit"] == 0, r
        a0 = int.from_bytes((work / "uC.a0").read_bytes()[8:16], "little")
        d = SF.decode(SF.NEW, sig)
        if d is None:
            assert a0 == 1, ("unpack accepted a non-canonical signature", i)
            n_rej += 1
            continue
        assert a0 == 0, ("unpack rejected a canonical signature", i)
        assert SF.narr_nodes((work / "uC.narr").read_bytes()) == d["nodes"], ("NARR", i)
        assert SF.ctrs((work / "uC.ctrs").read_bytes()) == d["counters"], ("CTRS", i)
        assert list((work / "uC.hid").read_bytes()) == d["hidig"] and d["hidig"][178] == d["sq"], ("HIDIG", i)
        assert (work / "uC.limbs").read_bytes() == bytes(152), ("LIMBS not zero", i)
        n_acc += 1
    return n_acc, n_rej


def unit_D(work, verify_ws, data, rng):
    """The splice fires on the read of node 171 (layer 3, level 0) and returns node 171 as read_sig_node does; a read
    of node 179 (level 8) is then a plain read."""
    def drv_for(node):
        def drv(A):
            A("li", "a0", node)
            A("jal", "ra", "rsn179")
            A("sd", "a4", 0, "zero")
            A("sd", "a5", 8, "zero")
            A("sd", "a6", 16, "zero")
            A("li", "t0", 1)
            A("li", "a0", 0)
            A("ecall")
        return drv
    write(with_driver(verify_ws, drv_for(FL.TOP_AUTH0)), data, work / "uD")
    write(with_driver(verify_ws, drv_for(179)), data, work / "uD179")
    (work / "uD.in").write_bytes(bytes(48 + SF.NEW.S))
    n171 = rng.randrange(69 << 121)
    (work / "uD.n171").write_bytes(narr_blob([n171])[:24])
    cases = [(0, True), (LIM - 1, True), (63 * P, True), (rng.randrange(LIM), True), (rng.randrange(LIM), True),
             (LIM, False), (64 * P - 1, False), (LIM + rng.randrange(64 * P - LIM), False)]
    n = 0
    for q, ok in cases:
        ds, sq = digits_of_q(q)
        assert sq < 64
        for gate, r in ((0, 0), (0xFFFF, (1 << 42) - 1), (rng.randrange(1 << 16), rng.randrange(1 << 42))):
            (work / "uD.n179").write_bytes(narr_blob([gate | r << 16])[:24])
            (work / "uD.digv").write_bytes(b"".join(le(d) for d in ds))
            (work / "uD.sq").write_bytes(bytes([sq]))
            loads = ["--load", 0x4660, work / "uD.n179", "--load", FL.DIGV, work / "uD.digv", "--load", 0x49B2, work / "uD.sq",
                     "--load", 0x3000 + 32 * FL.TOP_AUTH0, work / "uD.n171"]
            r_ = run(work, "verify", work / "uD", work / "uD.in", "--sig-bytes", SF.NEW.S, *loads,
                     "--dump", 0x4660, 24, work / "uD.out", "--dump", 0, 24, work / "uD.regs")
            assert r_["status"] == "halt", r_
            if ok:
                assert r_["exit"] == 0, ("splice rejected q below the limit", q)
                assert SF.narr_nodes((work / "uD.out").read_bytes() + bytes(5760 - 24))[0] == gate | r << 16 | q << 58
                assert SF.recompose(gate, r, tuple(ds), sq) == gate | r << 16 | q << 58
                assert SF.narr_nodes((work / "uD.regs").read_bytes() + bytes(5760 - 24))[0] == n171, "node 171 not returned"
            else:
                assert r_["exit"] == 1, ("splice accepted q >= 69 * 2^63", q)
                assert SF.recompose(gate, r, tuple(ds), sq) is None
            # the level-8 read of node 179 is a plain read: no range check, NARR[179] unchanged, its words returned
            r2 = run(work, "verify", work / "uD179", work / "uD.in", "--sig-bytes", SF.NEW.S, *loads,
                     "--dump", 0x4660, 24, work / "uD.out", "--dump", 0, 24, work / "uD.regs")
            assert r2["status"] == "halt" and r2["exit"] == 0, r2
            assert (work / "uD.out").read_bytes() == (work / "uD.n179").read_bytes() == (work / "uD.regs").read_bytes()
            n += 1
    return n


def unit_E(work, verify_ws, data, rng, n=300):
    """A counter at or above its radix cannot come out of the codec: unpack_sig on random SMALL values (uniform in
    [0, 2^1189), at the edges prod - 1, prod, and with every digit at radix - 1) either rejects (a0 = 1: SMALL >= prod)
    or leaves CTRS[1 + l] < htMaxCtr l, equal to the reference decode. (So the HT loop never frames a counter >=
    htMaxCtr: the ideal `probeHWots` rejects such a counter before hashing; the machine never meets one.)"""
    def drv(A):
        A("jal", "ra", "L_unpack_sig")
        A("sd", "a0", 8, "zero")
        A("li", "t0", 1)
        A("li", "a0", 0)
        A("ecall")
    write(with_driver(verify_ws, drv), data, work / "uE")
    base = SF.encode(SF.NEW, [0] * 180, [0, 0, 0, 0])
    smalls = [SF.NEW.prod - 1, SF.NEW.prod, SF.NEW.prod + 1, (1 << SF.NEW.small_bits) - 1]
    smalls += [rng.randrange(1 << SF.NEW.small_bits) for _ in range(n)]
    smalls += [rng.randrange(SF.NEW.prod) for _ in range(n)]
    acc = rej = 0
    for v in smalls:
        sig = SF.with_small(SF.NEW, base, v)
        (work / "uE.in").write_bytes(bytes(48) + sig)
        r = run(work, "verify", work / "uE", work / "uE.in", "--sig-bytes", SF.NEW.S, "--load", 0x2C00, work / "htp.bin",
                "--dump", 0, 16, work / "uE.a0", "--dump", 0x1350, 64, work / "uE.ctrs")
        assert r["status"] == "halt" and r["exit"] == 0, r
        a0 = int.from_bytes((work / "uE.a0").read_bytes()[8:16], "little")
        d = SF.decode(SF.NEW, sig)
        assert (a0 == 1) == (d is None) == (v >= SF.NEW.prod), ("codec range", v)
        if a0 == 0:
            ct = SF.ctrs((work / "uE.ctrs").read_bytes())
            assert ct == d["counters"] and all(c < h for c, h in zip(ct, HTMAX)), ("counter at or above its radix", ct)
            acc += 1
        else:
            rej += 1
    return acc, rej


def all_units(work, sign_ws, verify_ws, data, seed=20261206):
    rng = random.Random(seed)
    nA = unit_A(work, sign_ws, data)
    cases = vectors(rng)
    sigs = unit_B(work, sign_ws, data, cases)
    bad = []
    base = sigs[0]                                           # SMALL = 0: all-zero digits
    v = SF.small_value(SF.NEW, base)
    pad = bytearray(base)
    pad[SF.NEW.S - 1] |= 0x80
    bad.append(bytes(pad))
    bad.append(SF.with_small(SF.NEW, base, SF.NEW.prod))                       # top digit 64
    bad.append(SF.with_small(SF.NEW, base, (1 << SF.NEW.small_bits) - 1))
    pad2 = bytearray(sigs[1])
    pad2[SF.NEW.S - 1] |= 0x80
    bad.append(bytes(pad2))
    assert all(SF.decode(SF.NEW, s) is None for s in bad) and v == 0
    nC = unit_C(work, verify_ws, data, sigs + bad)
    nD = unit_D(work, verify_ws, data, rng)
    nE = unit_E(work, verify_ws, data, rng)
    return dict(counter_store=nA, pack=len(sigs), unpack_accepted=nC[0], unpack_rejected=nC[1], splice=nD,
                codec_counters_in_range=nE[0], codec_out_of_range_rejected=nE[1])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--work", default=str(WORK_DEFAULT))
    args = ap.parse_args()
    work = Path(args.work)
    work.mkdir(parents=True, exist_ok=True)
    t0 = time.time()
    subprocess.run(["clang", "-O2", "-Wall", "-o", str(work / "c1run"), str(HERE / "c1run.c")], check=True)
    (work / "zero64").write_bytes(bytes(64))
    (work / "htp.bin").write_bytes(htp_blob())
    sign_ws, verify_ws = words_of(IMG / "sign.code"), words_of(IMG / "verify.code")
    data = (IMG / "sign.data").read_bytes()
    assert data == (IMG / "verify.data").read_bytes()
    rep = all_units(work, sign_ws, verify_ws, data)
    print("units:", json.dumps(rep))
    # planted defects: (name, image, word index, leader word or new word)
    lw = {"sign": words_of(IMG / "leader_sign.code"), "verify": words_of(IMG / "leader_verify.code")}
    gc = int(json.loads((IMG / "layout.json").read_text())["sign"]["stubs"]["gcpk2"][0], 16)
    gidx = next(i for i in range((gc - 0x1000) // 4, len(sign_ws)) if rv.text(sign_ws[i], B.addr(i)) == "addi a1, zero, 42")
    rs = int(json.loads((IMG / "layout.json").read_text())["verify"]["stubs"]["rsn179"][0], 16)
    ridx = next(i for i in range((rs - 0x1000) // 4, len(verify_ws)) if rv.decode(verify_ws[i], B.addr(i))[0] == "bgeu")
    vf = int(json.loads((IMG / "layout.json").read_text())["verify"]["stubs"]["vf179n"][0], 16)
    pidx = next(i for i in range((vf - 0x1000) // 4, len(verify_ws)) if rv.decode(verify_ws[i], B.addr(i))[0] == "bne")
    muts = [("counter stored mod 402,717 (sign word 290)", "sign", {290: lw["sign"][290]}),
            ("pack counter radix 402,717 (sign words 1387, 1388)", "sign", {1387: lw["sign"][1387], 1388: lw["sign"][1388]}),
            ("unpack counter radix 402,717 (verify words 1063, 1064)", "verify", {1063: lw["verify"][1063], 1064: lw["verify"][1064]}),
            ("unpack last digit radix 69 (verify word 1107)", "verify", {1107: lw["verify"][1107]}),
            ("pad check removed (vf179n)", "verify", {pidx: 0x00000013}),
            ("q range check removed (rsn179)", "verify", {ridx: 0x00000013}),
            ("node 179 with 48 raw bits (gcpk2)", "sign", {gidx: rv.enc_i(48, 0, 0, rv.REG["a1"], 0x13)}),
            ("splice back on node 179 (stage 2 trigger)", "verify", {(rs - 0x1000) // 4: rv.enc_i(179, 0, 0, rv.REG["t0"], 0x13),
                                                                    (rs - 0x1000) // 4 + 38: rv.enc_i(179, 0, 0, rv.REG["a0"], 0x13)})]
    caught = 0
    for name, img, patch in muts:
        s2, v2 = list(sign_ws), list(verify_ws)
        tgt = s2 if img == "sign" else v2
        for i, w in patch.items():
            assert tgt[i] != w
            tgt[i] = w
        try:
            all_units(work, s2, v2, data)
            print(f"  {name:52s} NOT CAUGHT")
        except AssertionError as e:
            caught += 1
            print(f"  {name:52s} caught: {str(e)[:90]}")
    assert caught == len(muts), "a planted defect was not caught"
    print(f"{round(time.time() - t0, 1)} s")
    print(f"ALL CODEC TESTS PASSED ({caught} PLANTED DEFECTS CAUGHT)")


OWN = {}
for _k, _v in SL.items():
    OWN["L_" + _k] = _v
for _k, _v in VL.items():
    OWN.setdefault("L_" + _k, _v)
_lay = json.loads((IMG / "layout.json").read_text())
OWN["rsn179"] = int(_lay["verify"]["labels"]["rsn179"], 16)
OWN["L_sign_hwots_ok"] = SL["sign_hwots_ok"]
OWN["L_pack_sig"] = SL["pack_sig"]
OWN["L_unpack_sig"] = VL["unpack_sig"]

if __name__ == "__main__":
    main()
