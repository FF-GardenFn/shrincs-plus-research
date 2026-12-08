"""Build the three Tail7 images from the parent's literal words and the four fragments.

    python3 -B build.py [OUTDIR]      (default OUTDIR = ./images)

Writes OUTDIR/{keygen,sign,verify}.{code,data}, OUTDIR/{keygen,sign,verify}.lst, OUTDIR/layout.json.
Every emitted word is decoded by `rv.decode` and by the LLVM disassembler, and the two must agree on the
mnemonic; every parent word that is not one of the two replaced call words must be unchanged.
"""
from pathlib import Path
import hashlib, json, sys
import rv, leanwords as L, fragments as F

BASE = 0x1000


def addr(i):
    return BASE + 4 * i


def widx(a):
    return (a - BASE) // 4


# routines copied word for word from the parent's sign image into K1 (old start, old end)
K1_COPY = [
    ("run_chain", 0x21AC, 0x224C),       # 40 words
    ("hout_red", 0x224C, 0x2288),        # 15 words
    ("write_sig_node", 0x2288, 0x22A4),  # 7 words
    ("ht_build_tree", 0x26EC, 0x2AE0),   # 253 words (240 + the 13-word cache hook at rel 159)
    ("hbt_pad_leaf", 0x2E68, 0x2F0C),    # 41 words (40 + j hbt_wl)
]


def build():
    P = L.parent_lists()
    sign0, verify0 = P["signCode"], P["verifyCode"]
    assert len(sign0) == 2218 and len(verify0) == 1637
    assert sign0[F.SG_WORD44] == 0x63C010EF and verify0[F.VR_WORD352] == 0x57D000EF
    out = {}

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
