"""Build the three Tail7 images from the parent's literal words and the four fragments.

Tail8 port (2026-12-05): parent master #403 (`8de4a048`). `find_call_sites` locates the two call sites and every
parent address the fragments use by meaning (decoded words and the parent's labels) and asserts the constants of
fragments.py; K1 copies the #403 versions of the routines (run_chain is 47 words since #403: 40 + the 7-word
step-1 tail it branches to; hout_red is the 15 words #403 appended at the end of the sign image).

    python3 -B build.py [OUTDIR]      (default OUTDIR = ./images)

Writes OUTDIR/{keygen,sign,verify}.{code,data}, OUTDIR/{keygen,sign,verify}.lst, OUTDIR/layout.json.
Every emitted word is decoded by `rv.decode` and by the LLVM disassembler, and the two must agree on the
mnemonic; every parent word that is not one of the two replaced call words must be unchanged.
"""
from pathlib import Path
import hashlib, json, re, sys
import rv, leanwords as L, fragments as F

BASE = 0x1000


def addr(i):
    return BASE + 4 * i


def widx(a):
    return (a - BASE) // 4


# routines copied word for word from the parent's sign image into K1 (old start, old end); K1 keeps the order
# of the first version (run_chain, hout_red, write_sig_node, ht_build_tree, hbt_pad_leaf)
K1_COPY = [
    ("run_chain", 0x21AC, 0x2268),       # 47 words (#403: 40 + the step-1 tail at rel 40..46, `j rc_red+24`)
    ("hout_red", 0x32A8, 0x32E4),        # 15 words (#403: appended at the end of signCode, `li t3, 130`)
    ("write_sig_node", 0x2288, 0x22A4),  # 7 words
    ("ht_build_tree", 0x26EC, 0x2AE0),   # 253 words (240 + the 13-word cache hook at rel 159)
    ("hbt_pad_leaf", 0x2E68, 0x2F0C),    # 41 words (40 + j hbt_wl)
]
SIGN_WORDS, VERIFY_WORDS = 2233, 1660    # #403 (#375: 2218, 1637)


def parent_label_map(prefix):
    """name -> address of the parent's `{prefix}_PC_name` labels (Images.lean)."""
    text = L.PARENT_IMAGES.read_text()
    return {m.group(1): int(m.group(2), 16)
            for m in re.finditer(r"def %s_PC_(\w+) : BitVec 64 := 0x([0-9a-f]+)#64" % prefix, text)}


def parent_autolayout_len(prefix, name):
    text = (L.PARENT / "submission/ShrincsGolfCandidate/Bgs4/Machine/AutoLayout.lean").read_text()
    return int(re.search(r"def %s_LEN_%s : Nat := (\d+)" % (prefix, name), text).group(1))


def find_call_sites():
    """Find the two call sites by meaning and check every parent address fragments.py uses.

    sign: the single `jal ra, ht_build_tree` preceded by the layer-3 cache-build arguments (s1 = 3, s2 = 0, s3 = 9,
    s4 = -1, s10 = 22, s11 = 42); the image's other call of ht_build_tree (the per-layer build in the signing loop)
    is not preceded by them. verify: the single `jal ra, ht_ver_tree` of the image."""
    P = L.parent_lists()
    sign0, verify0 = P["signCode"], P["verifyCode"]
    SG, VR = parent_label_map("SG"), parent_label_map("VR")
    calls = lambda ws, tgt: [i for i, w in enumerate(ws) if w & 0xFFF == 0x0EF and rv.decode(w, addr(i))[2] == tgt]
    l3args = [rv.enc_i(3, 0, 0, rv.REG["s1"], 0x13), rv.enc_i(0, 0, 0, rv.REG["s2"], 0x13),
              rv.enc_i(9, 0, 0, rv.REG["s3"], 0x13), rv.enc_i(-1, 0, 0, rv.REG["s4"], 0x13),
              rv.enc_i(22, 0, 0, rv.REG["s10"], 0x13), rv.enc_i(42, 0, 0, rv.REG["s11"], 0x13)]
    sg_calls = calls(sign0, SG["ht_build_tree"])
    sg_l3 = [i for i in sg_calls if sign0[i - 6:i] == l3args]
    vr_calls = calls(verify0, VR["ht_ver_tree"])
    assert len(sg_l3) == 1 and len(vr_calls) == 1, (sg_calls, sg_l3, vr_calls)
    s44, v352 = sg_l3[0], vr_calls[0]
    # sign_fail: li t0, 1; li a0, 1; ecall
    sf = (SG["sign_fail"] - BASE) // 4
    assert sign0[sf:sf + 3] == [0x00100293, 0x00100513, 0x00000073], [hex(w) for w in sign0[sf:sf + 3]]
    got = dict(SG_WORD44=s44, SG_HT_BUILD_TREE=SG["ht_build_tree"], SG_POST_L3=addr(s44) + 4,
               SG_SIGN_FAIL=SG["sign_fail"], VR_WORD352=v352, VR_HT_VER_TREE=VR["ht_ver_tree"],
               VR_HOUT_RED=VR["hout_red"], VR_READ_SIG_NODE=VR["read_sig_node"], VR_POST_TREE=addr(v352) + 4)
    for k, v in got.items():
        assert getattr(F, k) == v, (k, hex(getattr(F, k)), hex(v))
    # the K1 copy ranges are the parent's routines: start labels and lengths
    for name, lo, hi in K1_COPY:
        assert SG[name] == lo, (name, hex(SG[name]), hex(lo))
    assert parent_autolayout_len("SG", "run_chain") == 47 and parent_autolayout_len("SG", "hout_red") == 15
    assert parent_autolayout_len("SG", "write_sig_node") == 7
    assert SG["hbt_pad_leaf"] + 4 * 41 == SG["ht_build_one_leaf"]
    assert SG["ht_build_tree"] + 4 * 253 == SG["muladd_limbs"]
    return dict(sign_call=(s44, addr(s44), sign0[s44]), verify_call=(v352, addr(v352), verify0[v352]),
                sign_other_calls=[(i, hex(addr(i))) for i in sg_calls if i != s44], **got)


def build():
    P = L.parent_lists()
    sign0, verify0 = P["signCode"], P["verifyCode"]
    assert len(sign0) == SIGN_WORDS and len(verify0) == VERIFY_WORDS
    assert sign0[F.SG_WORD44] == 0x63C010EF and verify0[F.VR_WORD352] == 0x57D000EF
    out = {"sites": find_call_sites()}

    # ---- sign: word 44 -> jal ra, W; append W and match_search ------------------------------------
    w_base = addr(len(sign0))
    W = F.sign_tramp(w_base, 0)            # first pass for the size
    ms_sign = w_base + 4 * len(W.words)
    W = F.sign_tramp(w_base, ms_sign)
    MS_S = F.match_search(ms_sign)
    sign_w44 = rv.enc_j(w_base - addr(F.SG_WORD44), 1)
    sign = list(sign0)
    sign[F.SG_WORD44] = sign_w44
    sign += W.words + MS_S.words
    out["sign"] = dict(words=sign, labels={"sign_tramp": w_base, "match_search": ms_sign,
                                            **{k: v for k, v in MS_S.labels.items()},
                                            **{k: v for k, v in W.labels.items()}},
                       replaced={F.SG_WORD44: (sign0[F.SG_WORD44], sign_w44)})

    # ---- verify: word 352 -> jal ra, VW; append VW ------------------------------------------------
    vw_base = addr(len(verify0))
    VW = F.verify_tail(vw_base)
    verify_w352 = rv.enc_j(vw_base - addr(F.VR_WORD352), 1)
    verify = list(verify0)
    verify[F.VR_WORD352] = verify_w352
    verify += VW.words
    out["verify"] = dict(words=verify, labels={"verify_tail": vw_base, **VW.labels},
                         replaced={F.VR_WORD352: (verify0[F.VR_WORD352], verify_w352)})

    # ---- keygen K1: glue, copied routines (relinked), match_search -------------------------------
    glue_len = len(F.keygen_glue(BASE, BASE, BASE).words)
    pos = addr(glue_len)
    newpos = {}
    for name, lo, hi in K1_COPY:
        newpos[name] = (lo, hi, pos)
        pos += hi - lo
    ms_kg = pos
    bt_kg = newpos["ht_build_tree"][2]
    G = F.keygen_glue(BASE, bt_kg, ms_kg)
    assert len(G.words) == glue_len
    MS_K = F.match_search(ms_kg)

    def remap(t):
        for name, (lo, hi, new) in newpos.items():
            if lo <= t < hi:
                return new + (t - lo)
        raise ValueError(f"target {t:#x} not in a copied routine")

    keygen = list(G.words)
    relinked = {}
    for name, lo, hi in K1_COPY:
        new = newpos[name][2]
        assert addr(len(keygen)) == new
        for a in range(lo, hi, 4):
            w = sign0[widx(a)]
            m, o, t = rv.decode(w, a)
            if t is not None and not (lo <= t < hi):
                npc = new + (a - lo)
                nw = rv.reencode_target(w, npc, remap(t))
                relinked[npc] = (name, (a - lo) // 4, w, nw, m, remap(t))
                w = nw
            keygen.append(w)
    keygen += MS_K.words
    klabels = {"keygen_glue": BASE, "match_search": ms_kg, **G.labels, **MS_K.labels}
    for name, (lo, hi, new) in newpos.items():
        klabels[name] = new
    out["keygen"] = dict(words=keygen, labels=klabels, relinked=relinked, copied=newpos)

    out["fragments"] = dict(match_search=MS_S, sign_tramp=W, verify_tail=VW, keygen_glue=G, match_search_kg=MS_K)
    return out


def check(out):
    """Round-trip and cross-decoder checks; parent words unchanged outside the replaced ones."""
    P = L.parent_lists()
    for img in ("sign", "verify", "keygen"):
        ws = out[img]["words"]
        for i, w in enumerate(ws):
            pc = addr(i)
            m, o, _ = rv.decode(w, pc)
            t = L.llvm_text(w, pc)
            if t is None:
                raise SystemExit(f"{img} word {i} {w:08x}: LLVM cannot decode")
            lm = t.split()[0]
            alias = {"mv": "addi", "li": "addi", "j": "jal", "ret": "jalr", "beqz": "beq", "bnez": "bne",
                     "not": "xori", "sext.w": "addiw", "neg": "sub", "seqz": "sltiu", "snez": "sltu",
                     "bgez": "bge", "bltz": "blt", "blez": "bge", "bgtz": "blt", "nop": "addi", "jr": "jalr",
                     "bgt": "blt", "ble": "bge", "bgtu": "bltu", "bleu": "bgeu", "zext.b": "andi"}
            if lm != m and alias.get(lm) != m:
                raise SystemExit(f"{img} word {i} {w:08x}: decoders disagree: {m} {o} / {t}")
    for img, parent, k in (("sign", P["signCode"], F.SG_WORD44), ("verify", P["verifyCode"], F.VR_WORD352)):
        ws = out[img]["words"]
        diff = [i for i in range(len(parent)) if ws[i] != parent[i]]
        assert diff == [k], (img, diff)
    # match_search is identical up to its base in both images (position independent)
    a, b = out["fragments"]["match_search"].words, out["fragments"]["match_search_kg"].words
    assert a == b, "match_search differs between sign and keygen"
    for i, w in enumerate(a):
        op = w & 127
        assert op not in (0x17, 0x6F), f"match_search word {i}: AUIPC/JAL"
        if op == 0x67:
            assert w == 0x00008067, f"match_search word {i}: JALR other than ret"
    return True


def listing(words, labels):
    inv = {}
    for k, v in labels.items():
        inv.setdefault(v, []).append(k)
    lines = []
    for i, w in enumerate(words):
        pc = addr(i)
        for k in inv.get(pc, []):
            lines.append(f"{k}:")
        lines.append(f"{i:5d} {pc:06x} {w:08x}  {rv.text(w, pc)}")
    return "\n".join(lines) + "\n"


def main():
    outdir = Path(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).parent / "images")
    outdir.mkdir(parents=True, exist_ok=True)
    out = build()
    check(out)
    print("call sites:", json.dumps({k: (hex(v) if isinstance(v, int) else v) for k, v in out["sites"].items()}))
    g = L.gamma_data()
    meta = {}
    for img in ("keygen", "sign", "verify"):
        ws = out[img]["words"]
        data = b"" if img == "keygen" else g
        L.write_image(ws, data, outdir / img)
        (outdir / f"{img}.lst").write_text(listing(ws, out[img]["labels"]))
        code = b"".join(w.to_bytes(4, "little") for w in ws)
        meta[img] = dict(words=len(ws), code_bytes=len(code), data_bytes=len(data), bytes=len(code) + len(data),
                         code_sha256=hashlib.sha256(code).hexdigest(),
                         labels={k: hex(v) for k, v in sorted(out[img]["labels"].items(), key=lambda kv: kv[1])})
    meta["sign"]["replaced"] = {hex(addr(k)): [f"{a:08x}", f"{b:08x}"] for k, (a, b) in out["sign"]["replaced"].items()}
    meta["verify"]["replaced"] = {hex(addr(k)): [f"{a:08x}", f"{b:08x}"] for k, (a, b) in out["verify"]["replaced"].items()}
    meta["keygen"]["relinked"] = {hex(pc): dict(routine=n, rel=r, old=f"{a:08x}", new=f"{b:08x}", op=m, target=hex(t))
                                  for pc, (n, r, a, b, m, t) in sorted(out["keygen"]["relinked"].items())}
    meta["A"] = sum(meta[i]["bytes"] for i in ("keygen", "sign", "verify"))
    meta["fragments"] = {k: len(v.words) for k, v in out["fragments"].items()}
    (outdir / "layout.json").write_text(json.dumps(meta, indent=1) + "\n")
    print(json.dumps({k: (meta[k] if k in ("A", "fragments") else {x: meta[k][x] for x in ("words", "bytes", "code_sha256")})
                      for k in ("keygen", "sign", "verify", "A", "fragments")}, indent=1))


if __name__ == "__main__":
    main()
