"""Carry1 machine tooling: the Carry1 sign and verify images (stage 2), the leader's three images unchanged, and the
free-standing test image of the dense WOTS+C decoder group (`fragments.py`). Ported from `../../tail8/asm/build.py`
(2026-12-05); the base is the accepted 2,881-byte leader (#418, `../../.cache/master881/tree`, read only).

    python3 -B build.py [OUTDIR]      (default OUTDIR = ./images)

Writes OUTDIR/{sign,verify}.{code,data,lst} (Carry1: the leader's words with the patches of `flows.py`, then the
new stubs and the decoder group appended), OUTDIR/keygen.* (the leader's, unchanged), OUTDIR/leader_{keygen,sign,
verify}.* (the leader's own images, byte for byte), OUTDIR/group.{code,data,lst} (test driver + the group),
OUTDIR/layout.json. Checks of the Carry1 images: every patched word was the expected leader word, the images differ
from the leader's exactly at the patched indices before the appended code, the appended group equals
`fragments.group` at its base, and every word decodes under `rv.decode` and LLVM with the same mnemonic. Checks of
the rest:
  - the leader's images: 363 / 1,683 / 1,200 words, data = d180SelData (4,600 bytes, sha256 of the Images.lean
    header), byte sizes 1,452 / 11,332 / 9,400, total 22,184 (`image_sizes`, `algorithm_bytes`);
  - every word of every image decodes under `rv.decode` and under LLVM with the same mnemonic;
  - the group assembled with the donor's constants is #403's signCode[695:1131] and verifyCode[710:1146] bit for
    bit (the source is a faithful transcription), and with the leader's constants differs only in immediates.
"""
from pathlib import Path
import hashlib, json, sys
import rv, leanwords as L, fragments as F, flows as FL

BASE = 0x1000
LEADER_WORDS = {"keygenCode": 363, "signCode": 1683, "verifyCode": 1200}
LEADER_BYTES = {"keygen": 1452, "sign": 11332, "verify": 9400}
LEADER_A = 22184
DONOR_SIGN_IDX, DONOR_VERIFY_IDX, DONOR_GROUP_LEN = 695, 710, 436

# the test image's memory (bare mode; nothing else lives in this image's RAM)
CMD, RES = 0x100000, 0x180000            # 64-byte commands and results
OP = dict(halt=0, check=1, unrank=2, decode=3, div=4, build=5, half0=6, half1=7)

ALIAS = {"mv": "addi", "li": "addi", "j": "jal", "ret": "jalr", "beqz": "beq", "bnez": "bne",
         "not": "xori", "sext.w": "addiw", "neg": "sub", "seqz": "sltiu", "snez": "sltu",
         "bgez": "bge", "bltz": "blt", "blez": "bge", "bgtz": "blt", "nop": "addi", "jr": "jalr",
         "bgt": "blt", "ble": "bge", "bgtu": "bltu", "bleu": "bgeu", "zext.b": "andi"}


def addr(i):
    return BASE + 4 * i


def check_words(name, ws, base=BASE):
    """Every word decodes under rv.decode and LLVM with the same mnemonic."""
    for i, w in enumerate(ws):
        pc = base + 4 * i
        m, o, _ = rv.decode(w, pc)
        t = L.llvm_text(w, pc)
        if t is None:
            raise SystemExit(f"{name} word {i} {w:08x}: LLVM cannot decode")
        lm = t.split()[0]
        if lm != m and ALIAS.get(lm) != m:
            raise SystemExit(f"{name} word {i} {w:08x}: decoders disagree: {m} {o} / {t}")
    return len(ws)


def leader():
    P = L.parent_lists()
    for k, n in LEADER_WORDS.items():
        assert len(P[k]) == n, (k, len(P[k]))
    sel = L.sel_data()
    imgs = {"keygen": (P["keygenCode"], b""), "sign": (P["signCode"], sel), "verify": (P["verifyCode"], sel)}
    sizes = {k: 4 * len(c) + len(d) for k, (c, d) in imgs.items()}
    assert sizes == LEADER_BYTES and sum(sizes.values()) == LEADER_A, sizes
    return imgs


def donor_check():
    """The group's source with the donor's constants reproduces #403's words at both of its places."""
    D = L.donor_lists()
    out = {}
    for img, idx in (("signCode", DONOR_SIGN_IDX), ("verifyCode", DONOR_VERIFY_IDX)):
        ref = D[img][idx:idx + DONOR_GROUP_LEN]
        A = F.group(addr(idx), F.DONOR)
        assert len(A.words) == DONOR_GROUP_LEN, len(A.words)
        bad = [i for i in range(DONOR_GROUP_LEN) if A.words[i] != ref[i]]
        assert not bad, (img, [(i, f"{A.words[i]:08x}", f"{ref[i]:08x}") for i in bad[:8]])
        assert F.sizes(A) == F.DONOR_WORDS, F.sizes(A)
        lab = {v: k for k, v in L.label_map("SG" if img == "signCode" else "VR", L.DONOR_IMAGES).items()}
        for r in F.ROUTINES:
            assert lab.get(A.labels[r]) == r, (img, r, hex(A.labels[r]))
        out[img] = dict(index=idx, words=len(ref), sha256=hashlib.sha256(b"".join(w.to_bytes(4, "little") for w in ref)).hexdigest())
    return out


def word_diff(P1, P2):
    """Words of the group that differ between two parameter sets (same base): (index, routine, old, new)."""
    A, B = F.group(0x10000, P1), F.group(0x10000, P2)
    assert len(A.words) == len(B.words)
    starts = sorted((A.labels[r], r) for r in F.ROUTINES)
    def routine(i):
        pc = 0x10000 + 4 * i
        return [r for s, r in starts if s <= pc][-1]
    return [(i, routine(i), rv.text(a, 0x10000 + 4 * i), rv.text(b, 0x10000 + 4 * i))
            for i, (a, b) in enumerate(zip(A.words, B.words)) if a != b]


def test_driver(A, P):
    """The free-standing test image's driver (not part of the deliverable group): runs the 64-byte commands at CMD
    until op 0, writes 64-byte results at RES, halts 0. s0-s9 hold sentinels the routines must preserve."""
    F.li32(A, "s10", CMD)
    F.li32(A, "s11", RES)
    for i, r in enumerate(("s0", "s1", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9")):
        A("li", r, 0x5A0 + i)
    A.label("drv_loop")
    A("ld", "t0", 0, "s10")
    A("beqz", "t0", "drv_halt")
    for name in ("check", "unrank", "decode", "div", "build", "half0", "half1"):
        A("li", "t1", OP[name])
        A("beq", "t0", "t1", "drv_" + name)
    A("li", "t0", 2)                                   # unknown op: unknown syscall, a fault
    A("ecall")
    A.label("drv_next")
    A("addi", "s10", "s10", 64)
    A("addi", "s11", "s11", 64)
    A("j", "drv_loop")
    A.label("drv_halt")
    A("li", "t0", 1)
    A("li", "a0", 0)
    A("ecall")

    def clear_digits():
        F.li32(A, "t2", P.digits)
        for o in (0, 8, 16):
            A("sd", "zero", o, "t2")

    def store_digits(off):
        F.li32(A, "t2", P.digits)
        for o in (0, 8, 16):
            A("ld", "t3", o, "t2")
            A("sd", "t3", off + o, "s11")

    def load_hout():
        F.li32(A, "t2", P.hout)
        for o in (0, 8, 16, 24):
            A("ld", "t3", 16 + o, "s10")
            A("sd", "t3", o, "t2")

    A.label("drv_check")                              # [8] l, [16..48) answer -> a0, a1, a2, a3, a7
    load_hout()
    A("ld", "a0", 8, "s10")
    A("jal", "ra", "check_hwots_carry")
    for i, r in enumerate(("a0", "a1", "a2", "a3", "a7")):
        A("sd", r, 8 * i, "s11")
    A("j", "drv_next")

    A.label("drv_unrank")                             # [8] l, [16] rank lo, [24] rank hi -> a0, digits
    clear_digits()
    A("ld", "a0", 8, "s10")
    A("ld", "a1", 16, "s10")
    A("ld", "a2", 24, "s10")
    A("jal", "ra", "wots_unrank")
    A("sd", "a0", 0, "s11")
    store_digits(8)
    A("j", "drv_next")

    A.label("drv_decode")                             # check, then unrank of the rank if accepted
    clear_digits()
    load_hout()
    A("ld", "a0", 8, "s10")
    A("jal", "ra", "check_hwots_carry")
    for i, r in enumerate(("a0", "a1", "a2", "a3")):
        A("sd", r, 8 * i, "s11")
    A("beqz", "a0", "drv_next")
    A("mv", "a2", "a3")
    A("ld", "a0", 8, "s10")
    A("jal", "ra", "wots_unrank")
    A("sd", "a0", 32, "s11")
    store_digits(40)
    A("j", "drv_next")

    A.label("drv_div")                                # [8] hi, [16] lo, [24] d -> a0, a1
    A("ld", "a0", 8, "s10")
    A("ld", "a1", 16, "s10")
    A("ld", "a2", 24, "s10")
    A("jal", "ra", "divmod128_64")
    A("sd", "a0", 0, "s11")
    A("sd", "a1", 8, "s11")
    A("j", "drv_next")

    A.label("drv_build")                              # [8] g
    A("ld", "a0", 8, "s10")
    A("jal", "ra", "wots_build_dp")
    A("j", "drv_next")

    for name, fn in (("half0", "unrank_half0"), ("half1", "unrank_half1")):
        A.label("drv_" + name)                        # [8] k or H, [16] s, [24] r, [32] dp_ptr, [40] stride, [48] w
        clear_digits()
        for i, r in enumerate(("a0", "a1", "a2")):
            A("ld", r, 8 + 8 * i, "s10")
        F.li32(A, "a3", P.digits)
        for i, r in enumerate(("a4", "a5", "a6")):
            A("ld", r, 32 + 8 * i, "s10")
        A("jal", "ra", fn)
        A("sd", "a0", 0, "s11")
        A("sd", "a3", 32, "s11")
        store_digits(8)
        A("j", "drv_next")


def group_image(P=F.LEADER):
    """The test image: driver at 0x1000, the group after it (its own labels resolved inside one assembly)."""
    A = rv.Asm(BASE)
    test_driver(A, P)
    A.label("group")
    F.check_hwots_carry(A, P)
    F.wots_build_dp(A, P)
    F.divmod128_64(A, P)
    F.unrank_half0(A, P)
    F.unrank_half1(A, P)
    F.wots_unrank(A, P)
    A.assemble()
    G = F.group(A.labels["group"], P)                 # the same words as the deliverable assembly at that base
    gi = (A.labels["group"] - BASE) // 4
    assert A.words[gi:] == G.words
    return A, G


def leader_labels(prefix):
    """name -> address of the leader's labels: Images.lean, then AutoLayout.lean (ttab, gcpk, ...)."""
    import re
    out = L.label_map(prefix)
    text = (L.PARENT_BGS4 / "Machine/AutoLayout.lean").read_text()
    for m in re.finditer(r"def %s_PC_(\w+) : BitVec 64 := 0x([0-9a-f]+)#64" % prefix, text):
        out.setdefault(m.group(1), int(m.group(2), 16))
    return out


def carry1_image(which, P=F.LEADER):
    """The Carry1 sign or verify image: (words, labels, info)."""
    pre, name = {"sign": ("SG", "signCode"), "verify": ("VR", "verifyCode")}[which]
    leader_ws = L.parent_lists()[name]
    E = {"L_" + k: v for k, v in leader_labels(pre).items()}
    if which == "sign":
        E["L_pack_sig_1437"] = addr(1437)
        assert leader_ws[1436] == 0x2780006F and rv.decode(leader_ws[1436], addr(1436))[2] == E["L_gcpk"]
        assert leader_ws[1437] == 0x05000313                       # li t1, 80: pack_sig's output copy
    else:
        assert rv.decode(leader_ws[1159], addr(1159))[2] == addr(1185)   # j vf179 (verify words 1185..1199)
    stubs = FL.SIGN_STUBS if which == "sign" else FL.VERIFY_STUBS
    patches = FL.SIGN_PATCHES if which == "sign" else FL.VERIFY_PATCHES
    base = addr(len(leader_ws))
    A = rv.Asm(base, E)
    for st in stubs:
        st(A, P)
    A.label("group")
    for r in (F.check_hwots_carry, F.wots_build_dp, F.divmod128_64, F.unrank_half0, F.unrank_half1, F.wots_unrank):
        r(A, P)
    A.assemble()
    labels = dict(E)
    labels.update(A.labels)
    G = F.group(A.labels["group"], P)
    gi = (A.labels["group"] - base) // 4
    assert A.words[gi:] == G.words, "appended group differs from fragments.group at its base"
    ws = list(leader_ws)
    replaced = {}
    for idx, old, ins, why in patches:
        assert ws[idx] == old, (which, idx, f"{ws[idx]:08x}", f"{old:08x}")
        one = rv.Asm(addr(idx), labels)
        one(*ins)
        one.assemble()
        ws[idx] = one.words[0]
        replaced[idx] = (old, ws[idx], rv.text(old, addr(idx)), rv.text(ws[idx], addr(idx)), why)
    ws += A.words
    diff = [i for i in range(len(leader_ws)) if ws[i] != leader_ws[i]]
    assert diff == sorted(replaced), (which, diff)
    own = {k: v for k, v in A.labels.items()}
    info = dict(appended_base=base, appended_words=len(A.words), group_base=A.labels["group"], group_words=len(G.words),
                stubs={st.__name__: (A.labels[st.__name__], 0) for st in stubs}, replaced=replaced, own_labels=own)
    order = [st.__name__ for st in stubs] + ["group"]
    for i, n in enumerate(order[:-1]):
        info["stubs"][n] = (A.labels[n], (A.labels[order[i + 1]] - A.labels[n]) // 4)
    return ws, labels, info


def listing(words, labels, base=BASE):
    inv = {}
    for k, v in labels.items():
        inv.setdefault(v, []).append(k)
    lines = []
    for i, w in enumerate(words):
        pc = base + 4 * i
        for k in inv.get(pc, []):
            lines.append(f"{k}:")
        lines.append(f"{i:5d} {pc:06x} {w:08x}  {rv.text(w, pc)}")
    return "\n".join(lines) + "\n"


def main():
    outdir = Path(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).parent / "images")
    outdir.mkdir(parents=True, exist_ok=True)
    meta = {}
    imgs = leader()
    for name, (ws, data) in imgs.items():
        check_words(name, ws)
        L.write_image(ws, data, outdir / ("leader_" + name))
        labs = leader_labels({"keygen": "KG", "sign": "SG", "verify": "VR"}[name])
        (outdir / f"leader_{name}.lst").write_text(listing(ws, labs))
        if name == "keygen":
            L.write_image(ws, data, outdir / name)
            (outdir / f"{name}.lst").write_text(listing(ws, labs))
        code = b"".join(w.to_bytes(4, "little") for w in ws)
        meta[name] = dict(words=len(ws), code_bytes=len(code), data_bytes=len(data), bytes=len(code) + len(data),
                          code_sha256=hashlib.sha256(code).hexdigest(), data_sha256=hashlib.sha256(data).hexdigest())
    meta["A"] = sum(meta[k]["bytes"] for k in ("keygen", "sign", "verify"))
    assert meta["A"] == LEADER_A
    meta = {"leader_" + k if k in ("keygen", "sign", "verify") else ("leader_A" if k == "A" else k): v for k, v in meta.items()}
    sel = L.sel_data()
    for which in ("sign", "verify"):
        ws, labels, info = carry1_image(which)
        check_words("carry1 " + which, ws)
        L.write_image(ws, sel, outdir / which)
        (outdir / f"{which}.lst").write_text(listing(ws, labels))
        code = b"".join(w.to_bytes(4, "little") for w in ws)
        meta[which] = dict(words=len(ws), code_bytes=len(code), data_bytes=len(sel), bytes=len(code) + len(sel),
                           code_sha256=hashlib.sha256(code).hexdigest(), appended_base=hex(info["appended_base"]),
                           appended_words=info["appended_words"], group_base=hex(info["group_base"]),
                           stubs={k: [hex(a), n] for k, (a, n) in info["stubs"].items()},
                           replaced={str(i): dict(pc=hex(addr(i)), old=f"{o:08x}", new=f"{n:08x}", old_text=ot,
                                                  new_text=nt, why=why)
                                     for i, (o, n, ot, nt, why) in sorted(info["replaced"].items())},
                           labels={k: hex(v) for k, v in sorted(info["own_labels"].items(), key=lambda kv: kv[1])})
    meta["keygen"] = dict(meta["leader_keygen"])
    meta["A"] = sum(meta[k]["bytes"] for k in ("keygen", "sign", "verify"))
    meta["donor_group"] = donor_check()
    A, G = group_image(F.LEADER)
    check_words("group image", A.words)
    check_words("group (leader constants)", G.words, G.base)
    L.write_image(A.words, b"", outdir / "group")
    (outdir / "group.lst").write_text(listing(A.words, A.labels))
    gsz = F.sizes(G)
    meta["group"] = dict(words=len(A.words), group_base=hex(G.base), group_words=len(G.words), routine_words=gsz,
                         group_bytes=4 * len(G.words),
                         labels={k: hex(v) for k, v in sorted(A.labels.items(), key=lambda kv: kv[1])},
                         group_sha256=hashlib.sha256(b"".join(w.to_bytes(4, "little") for w in G.words)).hexdigest(),
                         cmd=hex(CMD), res=hex(RES), ops=OP,
                         regions={g: [[hex(a), hex(b)] for a, b in S.regions()] for g, S in (("g0", F.LEADER.g0), ("g1", F.LEADER.g1))})
    diff = word_diff(F.DONOR, F.LEADER)
    meta["group"]["changed_vs_donor"] = [dict(index=i, routine=r, donor=a, leader=b) for i, r, a, b in diff]
    (outdir / "layout.json").write_text(json.dumps(meta, indent=1) + "\n")
    print(json.dumps({k: {x: meta[k][x] for x in ("words", "bytes", "code_sha256")}
                      for k in ("leader_keygen", "leader_sign", "leader_verify")}, indent=1))
    print(f"leader A = {meta['leader_A']} (leader images unchanged; every word decodes under rv.decode and LLVM)")
    for which in ("sign", "verify"):
        m = meta[which]
        print(f"carry1 {which}: {m['words']} words = {m['code_bytes']} + {m['data_bytes']} data = {m['bytes']} bytes "
              f"(leader {meta['leader_' + which]['bytes']}); {len(m['replaced'])} leader words replaced; appended "
              f"{m['appended_words']} words at {m['appended_base']} (stubs {sum(n for a, n in m['stubs'].values())}, "
              f"group 436 at {m['group_base']})")
    print(f"carry1 A = {meta['A']} (keygen {meta['keygen']['bytes']} unchanged)")
    print(f"donor group reproduced bit for bit: {json.dumps(meta['donor_group'])}")
    print(f"group with the leader's constants: {len(G.words)} words ({4 * len(G.words)} bytes), {gsz}; "
          f"{len(diff)} words differ from the donor's:")
    for i, r, a, b in diff:
        print(f"  {r:18s} +{i:3d}: {a:28s} -> {b}")
    print(f"test image: {len(A.words)} words, group at {G.base:#x}")


if __name__ == "__main__":
    main()
