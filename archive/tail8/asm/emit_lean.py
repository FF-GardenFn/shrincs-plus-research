"""Emit the Lean side of package M-asm from build.py's images.

Tail8 port (2026-12-05): writes into tail8/lean/ShrincsGolfCandidate (the overlay one level up), patching the
#403 parent's Images.lean and AutoLayout.lean (fresh copies of the parent's files plus our additions).

    python3 -B emit_lean.py code      -> lean/ShrincsGolfCandidate/Tail7/Machine/Code.lean
    python3 -B emit_lean.py images    -> lean/ShrincsGolfCandidate/Bgs4/Machine/Images.lean (patched copy)
    python3 -B emit_lean.py layout    -> lean/ShrincsGolfCandidate/Bgs4/Machine/AutoLayout.lean (patched copy)
"""
from pathlib import Path
import re, sys
import rv, leanwords as L, fragments as F, build as B

OVER = Path(__file__).resolve().parents[1] / "lean/ShrincsGolfCandidate"
PARENT_M = L.PARENT / "submission/ShrincsGolfCandidate/Bgs4/Machine"


def reg(i):
    return f".x{i}"


def instr_term(w, pc):
    """The `ShrincsGolf.Riscv.Instruction` that the contract's decoder must return, built from the fields."""
    m, _, _ = rv.decode(w, pc)
    op, rd, f3, r1, r2 = w & 127, (w >> 7) & 31, (w >> 12) & 7, (w >> 15) & 31, (w >> 20) & 31
    immI = (w >> 20) & 0xFFF
    immS = (((w >> 25) & 127) << 5) | ((w >> 7) & 31)
    immB = (((w >> 31) & 1) << 12) | (((w >> 7) & 1) << 11) | (((w >> 25) & 63) << 5) | (((w >> 8) & 15) << 1)
    immJ = (((w >> 31) & 1) << 20) | (((w >> 12) & 255) << 12) | (((w >> 20) & 1) << 11) | (((w >> 21) & 1023) << 1)
    if w == 0x73:
        t = ".ECALL"
    elif op == 0x37:
        t = f".LUI {reg(rd)} {w >> 12:#x}#20"
    elif op == 0x6F:
        t = f".JAL {reg(rd)} {immJ:#x}#21"
    elif op == 0x67:
        t = f".JALR {reg(rd)} {reg(r1)} {immI:#x}#12"
    elif op == 0x63:
        t = f".{m.upper()} {reg(r1)} {reg(r2)} {immB:#x}#13"
    elif op == 0x03:
        t = f".{m.upper()} {reg(rd)} {reg(r1)} {immI:#x}#12"
    elif op == 0x23:
        t = f".{m.upper()} {reg(r1)} {reg(r2)} {immS:#x}#12"
    elif op == 0x13 and m in ("slli", "srli", "srai"):
        t = f".{m.upper()} {reg(rd)} {reg(r1)} {(w >> 20) & 63}#6"
    elif op == 0x13:
        t = f".{m.upper()} {reg(rd)} {reg(r1)} {immI:#x}#12"
    elif op == 0x33:
        t = f".{m.upper()} {reg(rd)} {reg(r1)} {reg(r2)}"
    else:
        raise ValueError(m)
    return f"some (.base ({t}))" if " " in t else f"some (.base {t})"


def word_lines(A, indent="  "):
    """One word per line with its offset, mnemonic and note as a comment."""
    out = []
    n = len(A.words)
    i = 0
    pending = []
    for pc, w, text, note in A.lines:
        if pc is None:
            pending.append(text)
            continue
        lab = (" " + " ".join(pending)) if pending else ""
        pending = []
        sep = "," if i < n - 1 else ""
        txt = rv.text(w, pc)
        c = f"{i:3d} {pc:#06x}{lab} {txt}" + (f" ; {note}" if note else "")
        out.append(f"{indent}{w:#010x}#32{sep}  -- {c}")
        i += 1
    return "\n".join(out)


def decode_list(A, indent="    "):
    return (",\n").join(indent + instr_term(w, A.base + 4 * i) for i, w in enumerate(A.words))


def code_lean():
    out = B.build()
    B.check(out)
    fr = out["fragments"]
    MS, W, VW, G = fr["match_search"], fr["sign_tramp"], fr["verify_tail"], fr["keygen_glue"]
    sl, vl, kl = out["sign"]["labels"], out["verify"]["labels"], out["keygen"]["labels"]
    s44 = out["sign"]["replaced"][F.SG_WORD44]
    v352 = out["verify"]["replaced"][F.VR_WORD352]

    def frag(name, A, doc):
        return f"""{doc}
def {name} : List (BitVec 32) := [
{word_lines(A)}
]

theorem {name}_length : {name}.length = {len(A.words)} := rfl

/-- Every word decodes under the contract's decoder (`ShrincsGolf.Riscv.decodeInstruction`). -/
theorem {name}_decodes : {name}.all (fun w => (decodeInstruction w).isSome) = true := by decide

set_option maxRecDepth 4000 in
/-- The exact instruction of every word, as the contract's decoder returns it. -/
theorem {name}_decode : {name}.map decodeInstruction = [
{decode_list(A)}
  ] := rfl
"""
    ms_doc = f"""/-- `match_search` ({len(MS.words)} words). Issues exactly the queries of `matchLoop kl kr s6 s7 xL SEARCH_CAP 0`
    (`Tail7/Scheme.lean`): per trial `c`, `F1 = wireH 3 c 7 5 kl kr` (B1 = 0x1000), `F2 = wireH 3 0 3 6 s6 p`
    (B2 = 0x1040), `F3 = wireH 3 0 1 7 s7 q` (B3 = 0x1080), answers at HOUT = 0x1200, `p`, `q`, `xR` the
    `merkleNodeOf` of the answers (register form of `merkleNodeOf_regs`: `lo0 = w0`,
    `lo1 = ((w1 <<< 8) >>> 8) ||| ((w2 % 130) <<< 56)`; the parent #403's radix is 130); the test is lo1 bits
    `24..31` (node bits `88..95`).
    - Inputs: `ra` (return address); the L3 cache at `0x80000` (slot `(h, idx)` at `0x80000 + 32 * (2^(9-h) + idx)`):
      reads `kl = (5,14)` `0x803c0/8`, `kr = (5,15)` `0x803e0/8`, `s6 = (6,6)` `0x801c0/8`, `s7 = (7,2)` `0x800c0/8`,
      `xL.lo1 = (8,0)` `0x80048`.
    - Outputs: `a0 = 0` after a matching trial, with `(6,7)` `0x801e0/8` `:= merkleNodeOf a`, `(7,3)` `0x800e0/8`
      `:= merkleNodeOf b`, `(8,1)` `0x80060/8 := merkleNodeOf y` (lo0 and lo1 dwords; the hi dwords are not
      written and stay `0`); `a0 = 1` after `28672` failed trials, cache unchanged. Returns with `ret` (to `ra`).
    - Clobbers: `t0`-`t6`, `a0`-`a7` (x5-x7, x10-x17, x28-x31); memory `[0x1000, 0x10c0)` (all 24 dwords are
      written before the first HASH except B1.w1, B2.w4/5, B3.w4/5, which are written before the HASH that reads
      them) and `[0x1200, 0x1220)` (HASH output), and on success the six cache dwords. Preserves `sp`, `ra`, `gp`,
      `tp`, `s0`-`s11` (x1-x4, x8, x9, x18-x27); no stack.
    - Position independent: no AUIPC, no JAL; the only JALR is `ret` (`0x00008067`, offsets 77 and 93); ECALL at
      offsets 44, 56, 68; all branches are pc-relative inside the routine.
    - Loop invariant at `ms_loop` (offset 42): B1 = `[H1, *, kl.lo0, kl.lo1, kr.lo0, kr.lo1, 0, 0]`,
      B2 = `[H2, 0, s6.lo0, s6.lo1, *, *, 0, 0]`, B3 = `[H3, 0, s7.lo0, s7.lo1, *, *, 0, 0]`, `a3 = c < 28672`,
      `a4 = 28672`, `a5 = 130`, `t0 = 0`, `a1 = 64`, `a2 = 0x1200`, `a6 = xL.lo1`, `a7 = 0x1000`.
    Placed at `{sl['match_search']:#x}` in `signCode` and at `{kl['match_search']:#x}` in `keygenCode7`; identical words. -/"""
    w_doc = f"""/-- `sign_tramp` W ({len(W.words)} words) at `{sl['sign_tramp']:#x}` in `signCode` (right after the parent's last word,
    the `ret` of `hout_red` at `{sl['sign_tramp'] - 4:#x}`, which #403 appended), entered from sign word {F.SG_WORD44} (`{0x1000 + 4 * F.SG_WORD44:#x}`, now
    `jal ra, W`). Calls `ht_build_tree` (`{F.SG_HT_BUILD_TREE:#x}`) with the parent's arguments untouched (s1 = 3, s2 = 0, s3 = 9,
    s4 = -1, s10 = 22, s11 = 42), then `match_search` (`{sl['match_search']:#x}`); `a0 = 0` jumps to `{F.SG_POST_L3:#x}` (postL3, the
    parent's continuation, which needs only `sp` from the registers); `a0 = 1` jumps to `sign_fail`
    (`{F.SG_SIGN_FAIL:#x}`: `li t0, 1; li a0, 1; ecall`).
    Not position independent (absolute JAL targets); `ra` is overwritten and not restored. -/"""
    vw_doc = f"""/-- `verify_tail` VW ({len(VW.words)} words) at `{vl['verify_tail']:#x}` in `verifyCode` (right after the parent's last
    word), entered from verify word {F.VR_WORD352} (`{0x1000 + 4 * F.VR_WORD352:#x}`, now `jal ra, VW`, so `ra = {F.VR_POST_TREE:#x}`).
    - Inputs: the parent's registers at `0x1580`: `gp` = layer `l`, `s0` = `ab`, `s1` = `l`, `s2` = tree,
      `s3` = height (9 on layer 3), `s4` = leaf (`< 2^9`), `s5` = `ob`, `s8 = htL l`, `s9 = htW l - 1`.
    - Layers 0..2 (`gp ≠ 3`, offsets 0..2): `jal x0, ht_ver_tree` (`{F.VR_HT_VER_TREE:#x}`), a tail call: the routine returns to
      `ra = {F.VR_POST_TREE:#x}`, exactly as the parent's call did (3 extra steps).
    - Layer 3 (offsets 3..49): `s3 := 8`; `jal ra, ht_ver_tree` (climbs 8 levels; `HoutAt` the raw answer `cur` of
      the on-path root child); `li a0, 56; jal ra, hout_red` (`{F.VR_HOUT_RED:#x}`, moved there by #403: `a4, a5, a6 =
      merkleNodeOf cur`), saved in `t3, t4, t5`; `addi a0, s0, 8; jal ra, read_sig_node` (`{F.VR_READ_SIG_NODE:#x}`:
      `a4, a5, a6 = auth[8] = NARR[ab + 8]`);
      `copy7`: `a5 := (a5 &&& ~~~(255 <<< 24)) ||| (t4 &&& (255 <<< 24))`; `idx = leaf >>> 8`, bit 0 orders the
      children as in the parent's `hvt_go` (`cur` left when even); `w0 = 0x80003200 ||| (hiMask <<< 40)`
      (`packHdr0 0 2 3 0 8 0 hiMask`; node index `leaf / 2^9 = 0`), `w1 = s2`, `w6 = w7 = 0` in HBUF `0x1000`;
      HASH to HOUT `0x1200` (= `topRoot`); `jal x0, {F.VR_POST_TREE:#x}`.
    - Clobbers: `t0`-`t6`, `a0`-`a7`, `ra`, `s3` (8 on exit from layer 3); HBUF `[0x1000, 0x1040)`, HOUT, and
      what `ht_ver_tree`, `hout_red`, `read_sig_node` write. `sp`, `gp`, `tp`, `s0`-`s2`, `s4`-`s11` preserved.
    Not position independent (absolute JAL targets). -/"""
    g_doc = f"""/-- `keygen_glue` ({len(G.words)} words) at `0x1000` in `keygenCode7` (image K1). The rest of K1 is the parent sign
    image's `run_chain` (47, with the step-1 tail #403 added), `hout_red` (15), `write_sig_node` (7), `ht_build_tree`
    with the cache hook (253, `cs = 13`) and `hbt_pad_leaf` (41) copied word for word (nine call and branch words
    relinked), then `match_search` (94).
    - Inputs: the initial state (all registers 0 except `sp = 0x1000000`, so `s0 = s2 = s5 = 0`), `sk` at `0..31`.
    - Sets `s1 = 3`, `s3 = 9`, `s4 = -1`, `s10 = 22`, `s11 = 42`, `HT_PARAMS[3].N = 416` at `0x2dd0`; calls
      `ht_build_tree` ({kl['ht_build_tree']:#x}) and `match_search` ({kl['match_search']:#x}); `a0 = 1` halts with exit 1
      (offset 11 branches to `kg_halt`, offset 35); otherwise writes `wireH 3 0 0 8 xL xR` into HBUF `0x1000`
      (`w0 = 0x80003200`, `w1 = 0`, `w2..5` from slots `(8,0)` `0x80040/8` and `(8,1)` `0x80060/8`, `w6 = w7 = 0`), HASHes
      it with the answer written at the public-key address `32` (bytes `32..63`; the output is bytes `32..47`,
      `pkRootOf root`), and halts with exit 0.
    Not position independent (`jal ra` to fixed K1 addresses). -/"""
    text = f"""import ShrincsGolf.Riscv
import ShrincsGolfCandidate.Bgs4.Wire

/-!
# Tail7 machine code: the four hand-written fragments (package M-asm)

Generated by `tail8/asm/emit_lean.py` from `tail8/asm/fragments.py` (encoder `tail8/asm/rv.py`); every word was
decoded back by two independent decoders (the package's own and LLVM's) and the images were run in an emulator
(`tail8/asm/README.md`). Parent: the organizer's master #403 (`8de4a048`, `S = 2887`); the agreed field is node
bits `88..95`, the cap `28672`. The images that contain these fragments are the patched
`ShrincsGolfCandidate.Bgs4.Machine.Images` (`signCode`, `verifyCode`, `keygenCode7`); `AutoLayout` proves that
the slices of those images are these lists.

Each list carries one word per line with its offset, address, instruction and a note. `_decode` states the
exact instruction the contract's decoder returns for every word.
-/

namespace ShrincsGolfCandidate.Tail7.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4 ShrincsGolfCandidate.Bgs4.Wire

/-! ### The two replaced words -/

/-! On the parent #403 the two call sites are again sign word 44 and verify word 352 (found by meaning: the single
`jal ra, ht_build_tree` after the layer-3 build arguments, the single `jal ra, ht_ver_tree`), so the names keep their
indices. -/

/-- Sign word 44 (`0x10b0`) of the parent: `jal ra, ht_build_tree` (`{F.SG_HT_BUILD_TREE:#x}`). -/
def signWord44Parent : BitVec 32 := {s44[0]:#010x}#32
/-- Sign word 44 (`0x10b0`) of Tail7: `jal ra, sign_tramp` (`{sl['sign_tramp']:#x}`). -/
def signWord44 : BitVec 32 := {s44[1]:#010x}#32
/-- Verify word 352 (`0x1580`) of the parent: `jal ra, ht_ver_tree` (`{F.VR_HT_VER_TREE:#x}`). -/
def verifyWord352Parent : BitVec 32 := {v352[0]:#010x}#32
/-- Verify word 352 (`0x1580`) of Tail7: `jal ra, verify_tail` (`{vl['verify_tail']:#x}`). -/
def verifyWord352 : BitVec 32 := {v352[1]:#010x}#32

theorem signWord44_decode : decodeInstruction signWord44 = {instr_term(s44[1], 0x10B0)} := rfl
theorem verifyWord352_decode : decodeInstruction verifyWord352 = {instr_term(v352[1], 0x1580)} := rfl

/-! ### Frame headers (`packHdr0 TAG_CIRCUIT KIND_H_HT 3 nodeIdx heightField 0 0`) -/

theorem hdr_F1 : packHdr0 TAG_CIRCUIT KIND_H_HT 3 7 5 0 0 = {F.HDR_F1:#x}#64 := by decide
theorem hdr_F2 : packHdr0 TAG_CIRCUIT KIND_H_HT 3 3 6 0 0 = {F.HDR_F2:#x}#64 := by decide
theorem hdr_F3 : packHdr0 TAG_CIRCUIT KIND_H_HT 3 1 7 0 0 = {F.HDR_F3:#x}#64 := by decide
theorem hdr_root : packHdr0 TAG_CIRCUIT KIND_H_HT 3 0 8 0 0 = {F.HDR_ROOT:#x}#64 := by decide

/-! ### `match_search` (position independent; the same words in `signCode` and `keygenCode7`) -/

{frag("matchSearchCode", MS, ms_doc)}
/-! ### The signer's trampoline -/

{frag("signTrampCode", W, w_doc)}
/-! ### The verifier's tail -/

{frag("verifyTailCode", VW, vw_doc)}
/-! ### Key generation K1: the glue -/

{frag("keygenGlueCode", G, g_doc)}
end ShrincsGolfCandidate.Tail7.Machine
"""
    p = OVER / "Tail7/Machine/Code.lean"
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(text)
    print("wrote", p, len(text.splitlines()), "lines")


def lean_list(words):
    rows = []
    for i in range(0, len(words), 8):
        chunk = words[i:i + 8]
        last = i + 8 >= len(words)
        rows.append("  " + ", ".join(f"{w:#010x}#32" for w in chunk) + ("" if last else ","))
    return "\n".join(rows)


def replace_list(text, name, words):
    pat = re.compile(r"(def %s : List \(BitVec 32\) := \[\n)(.*?)(\n\])" % name, re.S)
    m = pat.search(text)
    assert m, name
    return text[:m.start(2)] + lean_list(words) + text[m.end(2):]


def images_lean():
    out = B.build()
    B.check(out)
    lay = {k: len(out[k]["words"]) for k in ("keygen", "sign", "verify")}
    g = L.gamma_len()
    assert g == 2208
    kb, sb, vb = 4 * lay["keygen"], 4 * lay["sign"] + g, 4 * lay["verify"] + g
    P = L.parent_lists()
    pk_b = 4 * len(P["keygenCode"])
    psb, pvb = 4 * len(P["signCode"]) + g, 4 * len(P["verifyCode"]) + g
    assert (pk_b, psb, pvb) == (1512, 11140, 8848)
    sl, vl = out["sign"]["labels"], out["verify"]["labels"]
    s_rep, v_rep = out["sign"]["replaced"][F.SG_WORD44], out["verify"]["replaced"][F.VR_WORD352]
    text = (PARENT_M / "Images.lean").read_text()
    text = replace_list(text, "signCode", out["sign"]["words"])
    text = replace_list(text, "verifyCode", out["verify"]["words"])
    old_doc = text[text.index("/-!"):text.index("-/") + 2]
    new_doc = f"""/-!
# Tail7 RV64IM program images (package M-asm, Tail8 port, 2026-12-05), patched from the parent #403

Parent (the organizer's master `8de4a048`, accepted pull request #403, `S = 2887` B, `C = 577400`,
`A_base = 21500` B, `A_compact = 20500` B; its images: keygen {len(P['keygenCode'])} instructions ({pk_b} B), sign
{len(P['signCode'])} instructions + {g} B ({psb} B), verify {len(P['verifyCode'])} instructions + {g} B ({pvb} B)): this file is the
parent's `Images.lean` with three changes, generated by `tail8/asm/emit_lean.py`:
- `signCode`: word {F.SG_WORD44} (`{0x1000 + 4 * F.SG_WORD44:#x}`) is `jal ra, sign_tramp` (`{s_rep[1]:#010x}`, was `{s_rep[0]:#010x}`,
  `jal ra, ht_build_tree`); `sign_tramp` ({len(out['fragments']['sign_tramp'].words)} words, `{sl['sign_tramp']:#x}`) and `match_search`
  ({len(out['fragments']['match_search'].words)} words, `{sl['match_search']:#x}`) appended. {lay['sign']} instructions + {g} B `d180GammaData` ({sb} bytes).
- `verifyCode`: word {F.VR_WORD352} (`{0x1000 + 4 * F.VR_WORD352:#x}`) is `jal ra, verify_tail` (`{v_rep[1]:#010x}`, was `{v_rep[0]:#010x}`,
  `jal ra, ht_ver_tree`); `verify_tail` ({len(out['fragments']['verify_tail'].words)} words, `{vl['verify_tail']:#x}`) appended. {lay['verify']} instructions +
  {g} B ({vb} bytes).
- new `keygenCode7` / `keygenImage7` (key generation K1, {lay['keygen']} instructions, {kb} bytes, `data = []`): glue
  (37 words), the sign image's `run_chain` (47 words), `hout_red`, `write_sig_node`, `ht_build_tree` (with the
  cache hook) and `hbt_pad_leaf` copied word for word with their nine call and branch words relinked, then
  `match_search`.
The fragments, with listings and their decoded instructions, are `ShrincsGolfCandidate.Tail7.Machine`
(`Tail7/Machine/Code.lean`); `AutoLayout` proves the slices equal them. The parent's `keygenCode` / `keygenImage`
({len(P['keygenCode'])} instructions, {pk_b} B) are kept unchanged for the files that import them; `submission` keeps them and the
2,887-byte sizes (the 2,886-byte submission is assembled by another package). New program bytes:
`A = {kb} + {sb} + {vb} = {kb + sb + vb}` (K1 keygen).
- `data` of sign/verify = `d180GammaData` (`blk = 32`, `168` anchors, `2,208 B` 16-byte aligned),
  loaded at `dataBase = SEL_BASE = 0xfff760`; `sp` starts there too.
-/"""
    text = text.replace(old_doc, new_doc)
    # keygenCode7 after gammaSelectCode, keygenImage7 after the images
    anchor = "def keygenImage : Image := ⟨keygenCode, []⟩"
    k7 = f"""/-- Tail7 key generation K1 ({lay['keygen']} instructions): see the module header and `Tail7.Machine.keygenGlueCode`. -/
def keygenCode7 : List (BitVec 32) := [
{lean_list(out['keygen']['words'])}
]

"""
    text = text.replace(anchor, k7 + anchor)
    text = text.replace("def verifyImage : Image := ⟨verifyCode, d180GammaData⟩",
                        "def verifyImage : Image := ⟨verifyCode, d180GammaData⟩\ndef keygenImage7 : Image := ⟨keygenCode7, []⟩")
    text = text.replace("theorem dataBase_keygen : Riscv.dataBase keygenImage = 0x1000000 := rfl",
                        "theorem dataBase_keygen : Riscv.dataBase keygenImage = 0x1000000 := rfl\n\n"
                        "theorem dataBase_keygen7 : Riscv.dataBase keygenImage7 = 0x1000000 := rfl")
    old_sizes = f"""theorem image_sizes :
    keygenImage.byteSize = {pk_b} ∧
    signImage.byteSize = {psb} ∧
    verifyImage.byteSize = {pvb} := by"""
    assert text.count(old_sizes) == 1
    text = text.replace(old_sizes, f"""theorem image_sizes :
    keygenImage.byteSize = {pk_b} ∧
    signImage.byteSize = {sb} ∧
    verifyImage.byteSize = {vb} := by""")
    old_ab = f"(submission.image .verify).byteSize = {pk_b + psb + pvb} := by"
    assert text.count(old_ab) == 1
    text = text.replace(old_ab, f"(submission.image .verify).byteSize = {pk_b + sb + vb} := by")
    old_adm = """set_option maxRecDepth 8000 in
theorem admission : submission.Admission := by
  decide +kernel
"""
    assert text.count(old_adm) == 1
    text = text.replace(old_adm, old_adm + f"""
/-! ### Tail7: the three new images together (K1 key generation; sizes (2,887 bytes) and layout still the parent's) -/

def submissionK7 : Submission where
  sizes := bgs4Sizes
  layout := bgs4Layout
  image
    | .keygen => keygenImage7
    | .sign   => signImage
    | .verify => verifyImage

set_option maxRecDepth 8000 in
theorem image_sizes7 :
    keygenImage7.byteSize = {kb} ∧
    signImage.byteSize = {sb} ∧
    verifyImage.byteSize = {vb} := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 8000 in
theorem algorithm_bytes7 :
    (submissionK7.image .keygen).byteSize +
    (submissionK7.image .sign).byteSize +
    (submissionK7.image .verify).byteSize = {kb + sb + vb} := by
  decide +kernel

set_option maxRecDepth 8000 in
theorem admission7 : submissionK7.Admission := by
  decide +kernel
""")
    p = OVER / "Bgs4/Machine/Images.lean"
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(text)
    print("wrote", p, "A =", kb + sb + vb, "sizes", kb, sb, vb)


def codeat(img, pfx, name):
    return f"""set_option maxRecDepth 100000 in
theorem codeAt_{pfx}_{name} : CodeAt {img} {pfx}_PC_{name} {pfx}_CODE_{name} :=
  ⟨by decide, by decide, by decide,
    (show ({img}.code.drop (({pfx}_PC_{name}.toNat - 0x1000) / 4)).take {pfx}_CODE_{name}.length = {pfx}_CODE_{name}
      from rfl) ▸ List.take_prefix _ _⟩
"""


def slice_block(img, code, pfx, name, idx, ln, pc_defined=True):
    pc = "" if pc_defined else f"def {pfx}_PC_{name} : BitVec 64 := {0x1000 + 4 * idx:#x}#64\n"
    return f"""def {pfx}_IDX_{name} : Nat := {idx}
def {pfx}_LEN_{name} : Nat := {ln}
{pc}def {pfx}_CODE_{name} : List (BitVec 32) := ({code}.drop {idx}).take {ln}
{codeat(img, pfx, name)}"""


def layout_lean():
    out = B.build()
    B.check(out)
    P = L.parent_lists()
    text = (PARENT_M / "AutoLayout.lean").read_text()
    ns, nv, nk = len(out["sign"]["words"]), len(out["verify"]["words"]), len(out["keygen"]["words"])
    text = text.replace("import ShrincsGolfCandidate.Bgs4.Machine.Rv\n",
                        "import ShrincsGolfCandidate.Bgs4.Machine.Rv\nimport ShrincsGolfCandidate.Tail7.Machine.Code\n", 1)
    ps, pv = len(P["signCode"]), len(P["verifyCode"])
    # (#403's own section headers still give the #375 counts 2218 and 1637; SG_WORDS and VR_WORDS are 2233 and 1660)
    for old, new in ((f"def SG_WORDS : Nat := {ps}", f"def SG_WORDS : Nat := {ns}"),
                     (f"def VR_WORDS : Nat := {pv}", f"def VR_WORDS : Nat := {nv}"),
                     ("/-! ## `signImage`: 2218 words (8872 B) -/", f"/-! ## `signImage`: {ns} words ({4 * ns} B; Tail7, the parent's {ps} + {ns - ps}) -/"),
                     ("/-! ## `verifyImage`: 1637 words (6548 B) -/", f"/-! ## `verifyImage`: {nv} words ({4 * nv} B; Tail7, the parent's {pv} + {nv - pv}) -/")):
        assert text.count(old) == 1, old
        text = text.replace(old, new)
    sl, vl, kl = out["sign"]["labels"], out["verify"]["labels"], out["keygen"]["labels"]
    W44 = out["sign"]["replaced"][F.SG_WORD44][1]
    W352 = out["verify"]["replaced"][F.VR_WORD352][1]
    sec = []
    sec.append(f"""/-! ## Tail7 (package M-asm): labels and slices of the new code

Generated by `tail8/asm/emit_lean.py` on the parent #403. Every label above keeps its parent value; `SG_WORDS` and
`VR_WORDS` are the new lengths. The fragments themselves are `ShrincsGolfCandidate.Tail7.Machine`
(`Tail7/Machine/Code.lean`). The call sites are sign word {F.SG_WORD44} and verify word {F.VR_WORD352}, as on #375. -/

open ShrincsGolfCandidate.Tail7.Machine (matchSearchCode signTrampCode verifyTailCode keygenGlueCode signWord44
  verifyWord352)

/-! ### `signImage`: the replaced call and the appended `sign_tramp`, `match_search` -/

def SG_PC_call_l3 : BitVec 64 := {0x1000 + 4 * F.SG_WORD44:#x}#64
def SG_PC_post_l3 : BitVec 64 := {F.SG_POST_L3:#x}#64
def SG_PC_sign_tramp : BitVec 64 := {sl['sign_tramp']:#x}#64
def SG_PC_w_fail : BitVec 64 := {sl['w_fail']:#x}#64
def SG_PC_match_search : BitVec 64 := {sl['match_search']:#x}#64
def SG_PC_ms_loop : BitVec 64 := {sl['ms_loop']:#x}#64
def SG_PC_ms_found : BitVec 64 := {sl['ms_found']:#x}#64

set_option maxRecDepth 100000 in
/-- Sign word {F.SG_WORD44} (`{0x1000 + 4 * F.SG_WORD44:#x}`) is `jal ra, sign_tramp`. -/
theorem signCode_word44 : signCode[{F.SG_WORD44}]? = some signWord44 := rfl

""")
    sec.append(slice_block("signImage", "signCode", "SG", "sign_tramp", (sl["sign_tramp"] - 0x1000) // 4, 5))
    sec.append(f"""set_option maxRecDepth 100000 in
theorem SG_CODE_sign_tramp_eq : SG_CODE_sign_tramp = signTrampCode := rfl

""")
    sec.append(slice_block("signImage", "signCode", "SG", "match_search", (sl["match_search"] - 0x1000) // 4, 94))
    sec.append(f"""set_option maxRecDepth 100000 in
theorem SG_CODE_match_search_eq : SG_CODE_match_search = matchSearchCode := rfl

/-! ### `verifyImage`: the replaced call and the appended `verify_tail` -/

def VR_PC_call_tree : BitVec 64 := {0x1000 + 4 * F.VR_WORD352:#x}#64
def VR_PC_post_tree : BitVec 64 := {F.VR_POST_TREE:#x}#64
def VR_PC_verify_tail : BitVec 64 := {vl['verify_tail']:#x}#64
def VR_PC_vw_top : BitVec 64 := {vl['vw_top']:#x}#64
def VR_PC_vw_cur_right : BitVec 64 := {vl['vw_cur_right']:#x}#64
def VR_PC_vw_hdr : BitVec 64 := {vl['vw_hdr']:#x}#64

set_option maxRecDepth 100000 in
/-- Verify word {F.VR_WORD352} (`{0x1000 + 4 * F.VR_WORD352:#x}`) is `jal ra, verify_tail`. -/
theorem verifyCode_word352 : verifyCode[{F.VR_WORD352}]? = some verifyWord352 := rfl

""")
    sec.append(slice_block("verifyImage", "verifyCode", "VR", "verify_tail", (vl["verify_tail"] - 0x1000) // 4, 50))
    sec.append(f"""set_option maxRecDepth 100000 in
theorem VR_CODE_verify_tail_eq : VR_CODE_verify_tail = verifyTailCode := rfl

/-! ### `keygenImage7` (K1): {nk} words ({4 * nk} B)

Layout: `keygen_glue` (37 words), the sign image's `run_chain` (47 words: the parent #403's 40 and the step-1 tail
it branches to), `hout_red` (15 words; at the end of `signCode` on #403), `write_sig_node` (7 words),
`ht_build_tree` (253 words, cache hook included, `cs = 13`), `hbt_pad_leaf` (41 words), `match_search`.
The copied routines' inner labels are the sign image's, moved by the same offset. -/

def KG7_WORDS : Nat := {nk}
set_option maxRecDepth 100000 in
theorem KG7_WORDS_eq : keygenCode7.length = KG7_WORDS := by decide

""")
    # labels: glue, copied routines with inner labels, match_search
    labs = {"keygen_glue": kl["keygen_glue"], "kg_halt": kl["kg_halt"]}
    sglab = L.parent_labels("SG")
    for name, (lo, hi, new) in out["keygen"]["copied"].items():
        for a, n in sorted(sglab.items()):
            if lo <= a < hi:
                labs[n] = new + (a - lo)
    labs.update({"match_search": kl["match_search"], "ms_loop": kl["ms_loop"], "ms_found": kl["ms_found"]})
    for n, a in sorted(labs.items(), key=lambda kv: kv[1]):
        sec.append(f"def KG7_PC_{n} : BitVec 64 := {a:#x}#64\n")
    sec.append("\n")
    k7 = out["keygen"]["words"]
    sec.append(slice_block("keygenImage7", "keygenCode7", "KG7", "keygen_glue", 0, 37, pc_defined=True))
    sec.append("""set_option maxRecDepth 100000 in
theorem KG7_CODE_keygen_glue_eq : KG7_CODE_keygen_glue = keygenGlueCode := rfl

""")
    sgidx = {"run_chain": 1131, "hout_red": 2218, "write_sig_node": 1186, "ht_build_tree": 1467, "hbt_pad_leaf": 1946}
    for name, (lo, hi, new) in out["keygen"]["copied"].items():
        idx, ln = (new - 0x1000) // 4, (hi - lo) // 4
        assert sgidx[name] == (lo - 0x1000) // 4
        sec.append(slice_block("keygenImage7", "keygenCode7", "KG7", name, idx, ln))
        rel = {r: nw for pc, (n, r, ow, nw, m, t) in out["keygen"]["relinked"].items() if n == name}
        for r, nw in rel.items():
            assert k7[idx + r] == nw
        assert all(k7[idx + i] == P["signCode"][sgidx[name] + i] for i in range(ln) if i not in rel)
        rhs = f"SG_CODE_{name}"
        for r in sorted(rel):
            rhs = f"({rhs}.set {r} {rel[r]:#010x}#32)"
        what = ("identical to the sign image's" if not rel else
                "the sign image's with the relinked words at rel " + ", ".join(map(str, sorted(rel))))
        sec.append(f"""set_option maxRecDepth 100000 in
/-- `{name}` in K1: {what}. -/
theorem KG7_CODE_{name}_eq : KG7_CODE_{name} = {rhs} := rfl

""")
    sec.append(slice_block("keygenImage7", "keygenCode7", "KG7", "match_search", (kl["match_search"] - 0x1000) // 4, 94))
    sec.append("""set_option maxRecDepth 100000 in
theorem KG7_CODE_match_search_eq : KG7_CODE_match_search = matchSearchCode := rfl

""")
    endl = "end ShrincsGolfCandidate.Bgs4.Machine.AutoLayout"
    assert text.rstrip().endswith(endl)
    text = text.rstrip()[: -len(endl)] + "".join(sec) + endl + "\n"
    p = OVER / "Bgs4/Machine/AutoLayout.lean"
    p.write_text(text)
    print("wrote", p)


if __name__ == "__main__":
    what = sys.argv[1]
    if what == "code":
        code_lean()
    elif what == "images":
        images_lean()
    elif what == "layout":
        layout_lean()
    else:
        raise SystemExit("unknown target")
