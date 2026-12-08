"""Changed from submission ecd2db1d: replace the terminal dense decoder and its table layout.

Run with python3 -B tools/fold_images.py [--check] [--source ORIGINAL] [--binary-out OUT].
The input can be the original or the regenerated entry. The preserved code and legacy bytes
are checked against ecd2db1d in both cases.
"""
import argparse
import hashlib
import re
import sys
from pathlib import Path

import params as P
import dense_ref as model

ROOT = Path(__file__).resolve().parents[1]
ASM = ROOT / "ref/asm"
SUB = ROOT / "submission"
M = Path("ShrincsGolfCandidate/F5_2871/Machine")
sys.path.insert(1, str(ASM))
import build
import emit_lean as emit
import leanwords
import rv
import tables

PREFIX = {"keygen": ("KG", 211), "sign": ("SG", 1665), "verify": ("VF", 1211)}
PREFIX_SHA = {
    "keygen": "3a38c754fb0db8b50df35cd8dce51826017fb92e2efa4dc472cd3cd4b72526fd",
    "sign": "f0af3c49cd5a61bd7583c4677ac19c70ef4ae4d3f2ca3613f914fd873143c92a",
    "verify": "a9d7917743aea29655ddfb519a1978f3fa5ed7da31b0f622cf910246a2b7af32",
}
OLD_DENSE_SHA = "5de5023be7022f1dfafee2d8c37500a96bacc2c3bf56a431091aef8f2e1bdd5b"
LEGACY_MASKED_SHA = "172916fd9361f8bfce9d0a1ebc5421d17f97a2b6011dc28d585d59dba38ee006"


def packed(words):
    return b"".join(w.to_bytes(4, "little") for w in words)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def header(source, body):
    return re.sub(r"/-!.*?-/", lambda _: "/-!\n" + body + "\n-/", source, count=1, flags=re.S)


def replace_one(pattern, repl, source):
    result, n = re.subn(pattern, lambda _: repl, source, flags=re.M)
    assert n == 1, (pattern, n)
    return result


def patch_data(original, lay, rank_bytes):
    assert len(original) == P.LEGACY_BYTES
    legacy, masked = bytearray(original), bytearray(original)
    for i, (sh, block) in enumerate(zip(model.LAYERS, lay["layers"])):
        off = 128 * i
        row = [int.from_bytes(original[k:k+8], "little") for k in range(off, off+128, 8)]
        assert (row[2], row[3], row[10], row[11]) == (sh.L, sh.w, sh.s, sh.P)
        assert row[4] + (row[5] << 64) == sh.T * sh.C
        assert row[9] == sh.u0 + (sh.m << 32)
        masked[off+48:off+72] = bytes(24)
        for f, x in enumerate((block["count_base"], block["split_base"], block["stride"]), 6):
            legacy[off+8*f:off+8*f+8] = x.to_bytes(8, "little")
    assert sha(masked) == LEGACY_MASKED_SHA
    data = rank_bytes + bytes(lay["pad"] + P.STACK_ROOM) + legacy
    assert len(data) == lay["data_bytes"] == (1 << 24) - lay["data_base"]
    assert lay["tables_hi"] <= lay["stack_lo"] == P.LEGACY_BASE - 256
    assert data[P.LEGACY_BASE-lay["data_base"]:] == legacy
    return bytes(legacy), data


def check_entry(code, addr, p, n, pre):
    def jump(at, rd, dest):
        assert rv.decode(code[(at-0x1000)//4], at) == ("jal", f"{rd}, {dest-at:+d}", dest)
    start = addr[p + "_PC_wots_eval_digest"]
    shim = addr[p + "_PC_" + p.lower() + "_entry_shim"]
    callee = addr[p + "_PC_" + ("gc_tb" if p == "SG" else "unpack_sig")]
    assert addr[p + "_PC_dense_eval"] == 0x1000 + 4*n
    jump(start, "zero", 0x1000 + 4*n)
    jump(0x1000, "ra", shim)
    i = (shim-0x1000)//4
    assert [rv.decode(w)[:2] for w in pre[i:i+2]] == [("lui", "sp, 0x1000"), ("addi", "sp, sp, -1200")]
    jump(shim+8, "zero", callee)


def autolayout(source, lay, labels, dense, code):
    text = header(source, """Derived from submissions ecf9306b, 8e750bc8 and c25fe452 (Apache 2.0).
Changed from submission ecd2db1d: certify the folded table addresses and both 157-word decoder slices.""")
    addrs = {"IMAGE_DATA_BASE": lay["data_base"], "DENSE_TABLES_LO": lay["tables_lo"],
             "DENSE_TABLES_HI": lay["tables_hi"], "STACK_ROOM_LO": lay["stack_lo"], "STACK_ROOM_HI": lay["stack_hi"]}
    for i, block in enumerate(lay["layers"]):
        for stem, key in (("DENSE_COUNT_BASE", "count_base"), ("DENSE_SPLIT_BASE", "split_base")):
            addrs[f"{stem}_{i}"] = block[key]
        name = f"DENSE_STRIDE_{i}"
        text = replace_one(rf"^abbrev {name} : Nat := \d+$", f"abbrev {name} : Nat := {block['stride']}", text)
    for name, a in addrs.items():
        text = replace_one(rf"^abbrev {name} : BitVec 64 := 0x[0-9a-f]+#64$", f"abbrev {name} : BitVec 64 := {a:#x}#64", text)

    lists, slices, _ = emit.parse_autolayout(source)
    assert len(slices) == source.count("theorem codeAt_")
    for t in slices:
        prog = t["image"].removesuffix("Image")
        n, k = t["drop"], t["take"]
        assert t["addr"] == 0x1000 + 4*n
        if t["name"] == "dense_eval":
            assert (t["lst"], n, k) == ("CODE_dense_eval", PREFIX[prog][1], len(lists["CODE_dense_eval"]))
            old = emit.thm_text(t)
            if old not in text:
                old = old.replace(f"= {t['lst']} := by decide",
                                  f"= {t['lst']} := by simp only [{prog}Image_code] <;> decide")
            assert old in text
            text = text.replace(old, emit.thm_text(dict(t, take=len(dense))))
        else:
            assert lists[t["lst"]] == code[prog][n:n+k], t["name"]
    text = replace_one(r"^def CODE_dense_eval : List \(BitVec 32\) := \[[^\]]*\]",
                       emit.fmt_list("CODE_dense_eval", dense, "(BitVec 32)", "#32", 8, 8), text)
    # Keep the entry's existing labels; derive all internal PCs from the assembled routine.
    for p, n in (PREFIX["sign"], PREFIX["verify"]):
        text = re.sub(rf"^abbrev {p}_PC_dn_\w+[^\n]*\n", "", text, flags=re.M)
        label_lines = [f"abbrev {p}_PC_{name} : BitVec 64 := {4*n+pc:#x}#64" for name, pc in labels.items()]
        text = replace_one(rf"^abbrev {p}_PC_dense_eval[^\n]*", "\n".join(label_lines), text)
    # Project the code before checking any closed slice equality.
    text = re.sub(r"(have h : \((keygen|sign|verify)Image\.code\.drop \d+\)\.take \d+ = \w+ := by)"
                  r"(?: simp only \[\2Image_code\] <;>)? decide \+kernel",
                  r"\1 simp only [\2Image_code] <;> decide +kernel", text)
    return text


def generate(source=SUB):
    path, auto = source/M/"Images.lean", source/M/"AutoLayout.lean"
    original, addr = leanwords.word_lists(path), leanwords.autolayout_abbrevs(auto)
    dense, labels = build.assemble(ASM/"src/f5d_dense.s")
    assert labels["dense_eval"] == 0x1000 and len(dense) == 157
    for i, w in enumerate(dense):
        target = rv.decode(w, 0x1000 + 4*i)[2]
        assert target is None or (0 <= target-0x1000 < 4*len(dense) and target % 4 == 0)
    lay, rank_bytes = tables.layout()
    legacy, data = patch_data(leanwords.byte_list("rodataBytes", path), lay, rank_bytes)
    code = {}
    for prog, (p, n) in PREFIX.items():
        old = original[prog+"Code"]
        pre, tail = old[:n], old[n:]
        assert len(pre) == n and sha(packed(pre)) == PREFIX_SHA[prog], prog
        if prog == "keygen":
            assert not tail
            code[prog] = pre
        else:
            assert tail == dense or (len(tail) == 131 and sha(packed(tail)) == OLD_DENSE_SHA), prog
            code[prog] = pre + dense
            check_entry(code[prog], addr, p, n, pre)
    sizes = {p: 4*len(words) + (0 if p == "keygen" else len(data)) for p, words in code.items()}
    lay.update(A=sum(sizes.values()), dense_eval={"sign": {"words": len(dense)}},
               patches=[], legacy_changes=[])
    images = emit.images_lean(lay, code, legacy)
    images = replace_one(r"^-- The total:[^\n]*\n-- [^\n]*\n-- [^\n]*",
                         "-- Sum the four certified lengths without comparing their payloads.", images)
    # Discard the image field before checking a closed size or buffer constraint.
    images = replace_one(r"^(theorem signature_bytes : [^\n]*?) := rfl$",
                         f"theorem signature_bytes : submission.sizes.signature = {P.SIG_BYTES} := by simp only [submission, SIG_BYTES]", images)
    images = images.replace("signature := 80 } := rfl", "signature := 80 } := by simp only [submission, f5Layout]")
    images = re.sub(r"simp only \[(dataBase_(?:keygen|sign|verify))\] <;> decide",
                    r"simp only [\1, submission] <;> decide", images)
    images = images.replace("refine ⟨by decide, fun program", "refine ⟨by simp only [submission] <;> decide, fun program")
    images = header(images, f"""# RV64IM program images: {P.SIG_BYTES}-byte signatures, {lay['A']} program bytes

Derived from submissions ecf9306b and 8e750bc8 (Apache 2.0).
Changed from submission ecd2db1d: replace the final decoder in sign and verify with the 157-word folded decoder and reserve 256 stack bytes.
Each sign and verify data segment has {len(rank_bytes):,} table bytes, {lay['pad']} padding bytes, {P.STACK_ROOM} stack bytes and {len(legacy):,} legacy bytes.
Only offsets +48, +56 and +64 in each layer's 128-byte legacy record change.""")
    return {"Images.lean": images, "AutoLayout.lean": autolayout(auto.read_text(), lay, labels, dense, code)}, code, data, lay


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=SUB)
    parser.add_argument("--binary-out", type=Path)
    parser.add_argument("--check", action="store_true")
    a = parser.parse_args()
    outputs, code, data, lay = generate(a.source)
    for name, contents in outputs.items():
        dest = SUB/M/name
        if a.check:
            assert dest.read_text() == contents, f"{name} differs from generated output"
        else:
            dest.write_text(contents)
    if a.binary_out:
        a.binary_out.mkdir(parents=True, exist_ok=True)
    for prog, words in code.items():
        d = b"" if prog == "keygen" else data
        if a.binary_out:
            (a.binary_out/(prog+".code")).write_bytes(packed(words))
            (a.binary_out/(prog+".data")).write_bytes(d)
        print(f"{prog}: {len(words)} words + {len(d)} data bytes = {4*len(words)+len(d)} bytes")
    print(f"A = {lay['A']}; tables [{lay['tables_lo']:#x}, {lay['tables_hi']:#x}), stack [{lay['stack_lo']:#x}, {lay['stack_hi']:#x})")
    for b in lay["layers"]:
        print(f"layer {b['layer']}: count {b['count_base']:#x}, split {b['split_base']:#x}, {b['m']-1} stored prefixes")


if __name__ == "__main__":
    main()
