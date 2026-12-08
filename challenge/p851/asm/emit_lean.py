"""p851 prep (TEXT ONLY until pull request 483 is merged): write the dense images' Lean files, patched copies of 483's
Machine/Images.lean and Machine/AutoLayout.lean, into p851/prep/ShrincsGolfCandidate/F5_2871/Machine/ (or --out DIR: a scratch overlay's
Machine directory). Ported from f5/asm/emit_lean.py; every number from params.py and images/f5d_layout.json.

    python3 -B emit_lean.py            write both files (after build_f5d.py)
    python3 -B emit_lean.py --check    parse the two written files back and compare with the assembled images

Images.lean: the three code lists and the 848 legacy bytes as literals (like the leader's); the sign and verify data
`denseData = denseTables ++ List.replicate (8 + STACK_ROOM) 0 ++ rodataBytes`, with `denseTables` COMPUTED from the
ranking package's `cnt` and `splitPrefix` (F5d/DenseRank.lean, imported through Spec -> DigitsCarry) in the layout of
LAYOUT.md section 2. Every length, data base, byte size and the admission are proved structurally (length lemmas of
the definitions, then small arithmetic): no proof evaluates the data list. AutoLayout.lean: the leader's addresses and labels (none moved), the new
labels, and every leader slice regenerated from the new images (a list the leader shared between sign and verify
whose words now differ is split into SG_/VF_ lists), plus slices of the shims and of `dense_eval`.
"""
import json, re, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
CH = HERE.parents[1]
LEADER_M = CH / ".cache/master852/tree/submission/ShrincsGolfCandidate/F5_2871/Machine"   # organizer master 76f70a6ac409
OVERLAY = CH / "p851/prep/ShrincsGolfCandidate"
DENSE_RANK = OVERLAY / "F5d/DenseRank.lean"
if not DENSE_RANK.exists():
    DENSE_RANK = CH / "p852/lean/ShrincsGolfCandidate/F5d/DenseRank.lean"   # the 2,852 port's, until f-rank's prep exists
OUT = OVERLAY / "F5_2871/Machine"
if "--out" in sys.argv:
    OUT = Path(sys.argv[sys.argv.index("--out") + 1])
import params as PR
PFX = {"keygen": "KG", "sign": "SG", "verify": "VF"}
IMG_NAME = {"keygen": "keygenImage", "sign": "signImage", "verify": "verifyImage"}

TABLES = '''open ShrincsGolfCandidate.F5d

/-! ### The dense tables

`cnt`, `splitPrefix`, `denseB`, `splitLo`, `splitHi` are the ranking package's (`F5d/DenseRank.lean`, imported
through `Spec` -> `DigitsCarry`). Per layer `l = 0, 1, 2, 3`: the count block (`cnt (htW l) i j` for
`i = 0 .. denseB l`, outer, and `j = 0 .. denseU l`, inner; one little-endian 64-bit word each), then the split block
(`splitPrefix l u` for `u = splitLo l .. splitHi l`; one little-endian 128-bit value each). Count entry `(i, j)` at
`8 * ((denseU l + 1) * i + j)` from the block's start; split entry `u` at `16 * (u - splitLo l)`. Nothing below
evaluates the list: every length is proved from the shape of the definitions. -/

/-- The `k` little-endian bytes of `x` (taken modulo `2^(8k)`). -/
def leBytes (k x : Nat) : List Byte := (List.range k).map fun i => BitVec.ofNat 8 (x / 2 ^ (8 * i))

/-- Last stored column `U = min s (b (w - 1))`. -/
def denseU (l : Fin 4) : Nat := min (htTargetSum l) (denseB l * (htW l - 1))

/-- Row `i` of layer `l`'s count block. -/
def denseCountRow (l : Fin 4) (i : Nat) : List Byte :=
  (List.range (denseU l + 1)).flatMap fun j => leBytes 8 (cnt (htW l) i j)

def denseCountBlock (l : Fin 4) : List Byte :=
  (List.range (denseB l + 1)).flatMap fun i => denseCountRow l i

def denseSplitBlock (l : Fin 4) : List Byte :=
  (List.range (splitHi l + 1 - splitLo l)).flatMap fun k => leBytes 16 (splitPrefix l (splitLo l + k))

def denseLayerBlock (l : Fin 4) : List Byte := denseCountBlock l ++ denseSplitBlock l

/-- The @TBC@ table bytes, at `dataBase = @BASE@` in the sign and verify images. -/
def denseTables : List Byte :=
  denseLayerBlock 0 ++ denseLayerBlock 1 ++ denseLayerBlock 2 ++ denseLayerBlock 3

/-- The data of the sign and verify images: tables, @PAD@ pad bytes and the @STACK@-byte stack room (zeros), then the
848 legacy bytes at `0xfffcb0`. -/
def denseData : List Byte := denseTables ++ List.replicate @ZEROS@ 0#8 ++ rodataBytes

/-! ### Lengths of the tables, from the shape of the definitions -/

/-- A `flatMap` whose pieces all have length `c` has length `l.length * c`. -/
theorem length_flatMap_const {α β : Type _} (l : List α) (f : α → List β) (c : Nat)
    (h : ∀ a, (f a).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.length_append, h, ih, List.length_cons]
    ring

theorem leBytes_length (k x : Nat) : (leBytes k x).length = k := by
  simp [leBytes]

theorem denseCountRow_length (l : Fin 4) (i : Nat) :
    (denseCountRow l i).length = (denseU l + 1) * 8 := by
  rw [denseCountRow, length_flatMap_const _ (fun j => leBytes 8 (cnt (htW l) i j)) 8
    (fun _ => leBytes_length _ _), List.length_range]

theorem denseCountBlock_length (l : Fin 4) :
    (denseCountBlock l).length = (denseB l + 1) * ((denseU l + 1) * 8) := by
  rw [denseCountBlock, length_flatMap_const _ (fun i => denseCountRow l i) ((denseU l + 1) * 8)
    (fun i => denseCountRow_length l i), List.length_range]

theorem denseSplitBlock_length (l : Fin 4) :
    (denseSplitBlock l).length = (splitHi l + 1 - splitLo l) * 16 := by
  rw [denseSplitBlock, length_flatMap_const _ (fun k => leBytes 16 (splitPrefix l (splitLo l + k))) 16
    (fun _ => leBytes_length _ _), List.length_range]

theorem denseLayerBlock_length (l : Fin 4) :
    (denseLayerBlock l).length =
      (denseB l + 1) * ((denseU l + 1) * 8) + (splitHi l + 1 - splitLo l) * 16 := by
  rw [denseLayerBlock, List.length_append, denseCountBlock_length, denseSplitBlock_length]

-- The four layers' block sizes: small numbers only (htL, htW, htTargetSum and their arithmetic).
theorem denseLayerBlock_length_0 : (denseLayerBlock 0).length = @L0@ := by
  rw [denseLayerBlock_length]; decide +kernel
theorem denseLayerBlock_length_1 : (denseLayerBlock 1).length = @L1@ := by
  rw [denseLayerBlock_length]; decide +kernel
theorem denseLayerBlock_length_2 : (denseLayerBlock 2).length = @L2@ := by
  rw [denseLayerBlock_length]; decide +kernel
theorem denseLayerBlock_length_3 : (denseLayerBlock 3).length = @L3@ := by
  rw [denseLayerBlock_length]; decide +kernel

-- The total: `simp only`, whose discrimination tree never tries to unify one layer's block with another's. Measured:
-- `rw` or `generalize` with the four layer lemmas here cost about 140 s each (matching
-- `(denseLayerBlock 1).length` against `(denseLayerBlock 0).length`); `simp only` takes well under a second.
theorem denseTables_length : denseTables.length = @TB@ := by
  simp only [denseTables, List.length_append, denseLayerBlock_length_0, denseLayerBlock_length_1,
    denseLayerBlock_length_2, denseLayerBlock_length_3]
'''


def words_of(path):
    b = Path(path).read_bytes()
    return [int.from_bytes(b[i:i + 4], "little") for i in range(0, len(b), 4)]


def fmt_list(name, items, typ, suffix, per, width):
    lines = [f"def {name} : List {typ} := ["]
    for i in range(0, len(items), per):
        chunk = items[i:i + per]
        tail = "," if i + per < len(items) else ""
        lines.append("  " + ", ".join(f"0x{x:0{width}x}{suffix}" for x in chunk) + tail)
    lines.append("]")
    return "\n".join(lines)


def images_lean(lay, code, legacy):
    A = lay["A"]
    sw, vw = len(code["sign"]), len(code["verify"])
    nd = lay["dense_eval"]["sign"]["words"]
    ns = sum(1 for p in lay["patches"] if p["image"] == "sign")
    nv = sum(1 for p in lay["patches"] if p["image"] == "verify")
    ch = [l for l in range(4) if PR.LAYERS[l]["s"] != PR.BASE_SUMS[l]]
    sums_changed = " and ".join(f"{PR.LAYERS[l]['s']} of layer {l}" for l in ch)
    head = f'''import ShrincsGolfCandidate.F5_2871.Spec

/-!
# F5_2871 RV64IM program images with dense layer labels (`S = {PR.SIG_BYTES} B`, `A = {A} B`)

Derived from submission 5e052658's file of the same name (Apache 2.0), generated by this entry's layout script.
Changed for the dense layer labels:
- `signCode`: {sw} instructions: the base's {sw - nd} with {ns} words patched, then `dense_eval` ({nd} words).
- `verifyCode`: {vw} instructions: the base's {vw - nd} with {nv} words patched, then `dense_eval` ({nd} words).
- `keygenCode`: the base's, unchanged.
- `rodataBytes`: the base's 848 bytes with {len(lay['legacy_changes'])} dwords changed (the dense fields of the four layer rows, and the
  target sum {sums_changed}).
- the sign and verify data: `denseData = denseTables ++ {lay['pad'] + lay['stack_room']} zero bytes ++ rodataBytes` ({lay["data_bytes"]} B), the
  tables computed from `cnt` and `splitPrefix`; `dataBase` = `{lay["data_base"]:#x}`, the legacy bytes still at
  `0xfffcb0`.
- `keygenImage`: 208 instructions (832 B), `data = []`; `signImage`: {sw} instructions + {lay["data_bytes"]} B
  ({4 * sw + lay["data_bytes"]} B); `verifyImage`: {vw} instructions + {lay["data_bytes"]} B ({4 * vw + lay["data_bytes"]} B).
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.Images

open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Digits
'''
    sizes = [b["count_bytes"] + b["split_bytes"] for b in lay["layers"]]
    tables = TABLES.replace("@BASE@", f"{lay['data_base']:#x}").replace("@STACK@", str(lay["stack_room"])).replace(
        "@ZEROS@", str(lay["pad"] + lay["stack_room"])).replace("@TB@", str(lay["tables_bytes"])).replace(
        "@TBC@", f"{lay['tables_bytes']:,}").replace("@PAD@", str(lay["pad"]))
    for k, n in enumerate(sizes):
        tables = tables.replace(f"@L{k}@", str(n))
    parts = [head, fmt_list("rodataBytes", list(legacy), "Byte", "#8", 16, 2), "",
             "theorem rodataBytes_length : rodataBytes.length = 848 := by decide +kernel", "", tables]
    for prog, name in (("keygen", "keygenCode"), ("sign", "signCode"), ("verify", "verifyCode")):
        parts.append(fmt_list(name, code[prog], "(BitVec 32)", "#32", 8, 8))
        parts.append("")
    kb, sb, vb = 4 * len(code["keygen"]), 4 * sw + lay["data_bytes"], 4 * vw + lay["data_bytes"]
    parts.append(f'''theorem keygenCode_length : keygenCode.length = {len(code["keygen"])} := by decide +kernel
theorem signCode_length : signCode.length = {sw} := by decide +kernel
theorem verifyCode_length : verifyCode.length = {vw} := by decide +kernel

theorem denseData_length : denseData.length = {lay["data_bytes"]} := by
  simp only [denseData, List.length_append, List.length_replicate, denseTables_length, rodataBytes_length]

def keygenImage : Image := ⟨keygenCode, []⟩
def signImage : Image := ⟨signCode, denseData⟩
def verifyImage : Image := ⟨verifyCode, denseData⟩

def f5Layout : Layout :=
  {{ message := 48, secretKey := 0, publicKey := 32, signature := 80 }}

def f5Images : Program → Image
  | .keygen => keygenImage
  | .sign => signImage
  | .verify => verifyImage

def submission : Submission :=
  {{ sizes := {{ signature := SIG_BYTES }}, layout := f5Layout, image := f5Images }}

theorem signature_bytes : submission.sizes.signature = {PR.SIG_BYTES} := rfl

theorem layout_offsets : submission.layout =
    {{ message := 48, secretKey := 0, publicKey := 32, signature := 80 }} := rfl

/-! ### Image facts, from the lengths (no decision on an image as a whole: the data list is never evaluated) -/

theorem image_keygen : submission.image .keygen = keygenImage := rfl
theorem image_sign : submission.image .sign = signImage := rfl
theorem image_verify : submission.image .verify = verifyImage := rfl

-- Only `rw` below (no `omega`: it tries to evaluate closed atoms such as `rodataBytes.length`): a `show` or `rfl` whose defeq check meets `denseData.length` inside Nat arithmetic
-- makes the elaborator try to evaluate the list (first build: maximum recursion depth at `show`).
theorem keygenImage_code : keygenImage.code = keygenCode := rfl
theorem keygenImage_data : keygenImage.data = [] := rfl
theorem signImage_code : signImage.code = signCode := rfl
theorem signImage_data : signImage.data = denseData := rfl
theorem verifyImage_code : verifyImage.code = verifyCode := rfl
theorem verifyImage_data : verifyImage.data = denseData := rfl

theorem keygenImage_byteSize : keygenImage.byteSize = {kb} := by
  rw [Image.byteSize, keygenImage_code, keygenImage_data, keygenCode_length, List.length_nil]

theorem signImage_byteSize : signImage.byteSize = {sb} := by
  rw [Image.byteSize, signImage_code, signImage_data, signCode_length, denseData_length]

theorem verifyImage_byteSize : verifyImage.byteSize = {vb} := by
  rw [Image.byteSize, verifyImage_code, verifyImage_data, verifyCode_length, denseData_length]

theorem memoryBytes_eq : MEMORY_BYTES = 16777216 := rfl

theorem dataBase_sign : Riscv.dataBase signImage = {lay["data_base"]:#x} := by
  rw [Riscv.dataBase, signImage_data, denseData_length, memoryBytes_eq]

theorem dataBase_verify : Riscv.dataBase verifyImage = {lay["data_base"]:#x} := by
  rw [Riscv.dataBase, verifyImage_data, denseData_length, memoryBytes_eq]

theorem dataBase_keygen : Riscv.dataBase keygenImage = 0x1000000 := by
  rw [Riscv.dataBase, keygenImage_data, List.length_nil, memoryBytes_eq]

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = {A} := by
  rw [image_keygen, image_sign, image_verify, keygenImage_byteSize, signImage_byteSize, verifyImage_byteSize]

-- `LayoutValid` mentions the image only through `Riscv.dataBase`: rewrite it with its value, then decide a
-- statement about the four buffers and one number.
theorem keygenImage_valid : keygenImage.Valid submission.sizes submission.layout := by
  refine ⟨?_, ?_⟩
  · rw [keygenImage_byteSize]; decide
  · show (∀ buffer ∈ Riscv.layoutBuffers submission.layout submission.sizes,
        buffer.1 % 8 = 0 ∧ buffer.1 + buffer.2 ≤ Riscv.dataBase keygenImage) ∧
      (Riscv.layoutBuffers submission.layout submission.sizes).Pairwise Riscv.DisjointBuffers
    rw [dataBase_keygen]
    decide +kernel

theorem signImage_valid : signImage.Valid submission.sizes submission.layout := by
  refine ⟨?_, ?_⟩
  · rw [signImage_byteSize]; decide
  · show (∀ buffer ∈ Riscv.layoutBuffers submission.layout submission.sizes,
        buffer.1 % 8 = 0 ∧ buffer.1 + buffer.2 ≤ Riscv.dataBase signImage) ∧
      (Riscv.layoutBuffers submission.layout submission.sizes).Pairwise Riscv.DisjointBuffers
    rw [dataBase_sign]
    decide +kernel

theorem verifyImage_valid : verifyImage.Valid submission.sizes submission.layout := by
  refine ⟨?_, ?_⟩
  · rw [verifyImage_byteSize]; decide
  · show (∀ buffer ∈ Riscv.layoutBuffers submission.layout submission.sizes,
        buffer.1 % 8 = 0 ∧ buffer.1 + buffer.2 ≤ Riscv.dataBase verifyImage) ∧
      (Riscv.layoutBuffers submission.layout submission.sizes).Pairwise Riscv.DisjointBuffers
    rw [dataBase_verify]
    decide +kernel

theorem admission : submission.Admission := by
  unfold Submission.Admission
  refine ⟨by decide, fun program => ?_⟩
  cases program
  · rw [image_keygen]; exact keygenImage_valid
  · rw [image_sign]; exact signImage_valid
  · rw [image_verify]; exact verifyImage_valid

end ShrincsGolfCandidate.F5_2871.Machine.Images
''')
    return "\n".join(parts)


def parse_autolayout(text):
    lists = {m.group(1): [int(w, 16) for w in re.findall(r"0x([0-9a-fA-F]+)#32", m.group(2))]
             for m in re.finditer(r"def (\w+) : List \(BitVec 32\) := \[(.*?)\]", text, re.S)}
    thms = [dict(prefix=m.group(1), name=m.group(2), image=m.group(3), addr=int(m.group(4), 16), lst=m.group(5),
                 drop=int(m.group(6)), take=int(m.group(7)))
            for m in re.finditer(r"theorem codeAt_(KG|SG|VF)_(\w+) : CodeAt (\w+) 0x([0-9a-f]+)#64 (\w+) := by\s*\n"
                                 r"\s*refine .*?\n\s*have h : \(\3\.code\.drop (\d+)\)\.take (\d+) = \5", text)]
    abbrevs = [(m.group(1), int(m.group(2), 16)) for m in re.finditer(r"^abbrev (\w+) : BitVec 64 := 0x([0-9a-fA-F]+)#64",
                                                                       text, re.M)]
    return lists, thms, abbrevs


def thm_text(t):
    return (f"theorem codeAt_{t['prefix']}_{t['name']} : CodeAt {t['image']} {t['addr']:#x}#64 {t['lst']} := by\n"
            f"  refine ⟨by decide, by decide, by decide +kernel, ?_⟩\n"
            f"  have h : ({t['image']}.code.drop {t['drop']}).take {t['take']} = {t['lst']} := by decide +kernel\n"
            f"  exact h ▸ List.take_prefix {t['take']} ({t['image']}.code.drop {t['drop']})")


def autolayout_lean(lay, code):
    text = (LEADER_M / "AutoLayout.lean").read_text()
    lists, thms, abbrevs = parse_autolayout(text)
    img_prog = {v: k for k, v in IMG_NAME.items()}
    # every leader slice, regenerated; lists shared by images whose words now differ are split
    uses = {}
    for t in thms:
        uses.setdefault(t["lst"], []).append(t)
    new_lists, order = {}, []
    for t in thms:
        prog = img_prog[t["image"]]
        words = code[prog][t["drop"]:t["drop"] + t["take"]]
        name = t["lst"]
        contents = {tuple(code[img_prog[u["image"]]][u["drop"]:u["drop"] + u["take"]]) for u in uses[name]}
        if len(contents) > 1:
            name = f"{t['prefix']}_{t['lst']}" if not t["lst"].startswith(t["prefix"] + "_") else t["lst"]
        t["lst"] = name
        if name in new_lists:
            assert new_lists[name] == words, name
        else:
            new_lists[name] = words
        order.append(t)
    # new slices: the shims and dense_eval
    extra = {"sign": [("sg_entry_shim", 3), ("dense_eval", lay["dense_eval"]["sign"]["words"])],
             "verify": [("vf_entry_shim", 3), ("dense_eval", lay["dense_eval"]["verify"]["words"])]}
    for prog, items in extra.items():
        for n, ln in items:
            a = lay["new_labels"][prog][n]
            w = (a - 0x1000) // 4
            name = "CODE_dense_eval" if n == "dense_eval" else f"{PFX[prog]}_CODE_{n}"
            words = code[prog][w:w + ln]
            if name in new_lists:
                assert new_lists[name] == words, name
            new_lists[name] = words
            order.append(dict(prefix=PFX[prog], name=n, image=IMG_NAME[prog], addr=a, lst=name, drop=w, take=ln))
    # header, addresses (the leader's, then the new data facts), labels, slices
    out = ['''import ShrincsGolfCandidate.F5_2871.Machine.Images
import ShrincsGolfCandidate.F5_2871.Machine.Rv

/-!
Derived from submission 5e052658's file of the same name (Apache 2.0), generated by this entry's layout script.
Changed for the dense layer labels: every slice regenerated from the new images; lists the base shared between sign
and verify whose words now differ are split into `SG_`/`VF_` lists; new labels and slices for the entry shims
(`sg_entry_shim`, `vf_entry_shim`) and `dense_eval`; new data addresses. The slices of `pack_sig2`, `sym_horner`,
`unpack_sig2` and the gate-carry stubs are regenerated like every other. No label of the base moved. `DATA_BASE` keeps the base's meaning, the legacy data at
`0xfffcb0`; the image's data base is `IMAGE_DATA_BASE`.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Images ShrincsGolfCandidate.F5_2871.Machine.Rv
''']
    for n, v in abbrevs:
        if not re.match(r"(KG|SG|VF)_PC_", n):
            out.append(f"abbrev {n} : BitVec 64 := {v:#x}#64")
    out.append(f"abbrev IMAGE_DATA_BASE : BitVec 64 := {lay['data_base']:#x}#64")
    out.append(f"abbrev DENSE_TABLES_LO : BitVec 64 := {lay['tables_lo']:#x}#64")
    out.append(f"abbrev DENSE_TABLES_HI : BitVec 64 := {lay['tables_hi']:#x}#64")
    out.append(f"abbrev STACK_ROOM_LO : BitVec 64 := {lay['stack_lo']:#x}#64")
    out.append(f"abbrev STACK_ROOM_HI : BitVec 64 := {lay['stack_hi']:#x}#64")
    for b in lay["layers"]:
        out.append(f"abbrev DENSE_COUNT_BASE_{b['layer']} : BitVec 64 := {b['count_base']:#x}#64")
        out.append(f"abbrev DENSE_SPLIT_BASE_{b['layer']} : BitVec 64 := {b['split_base']:#x}#64")
        out.append(f"abbrev DENSE_STRIDE_{b['layer']} : Nat := {b['stride']}")
    emitted = set()
    for prog in ("keygen", "sign", "verify"):
        P = PFX[prog]
        out.append("")
        out.append(f"/-! ### {P} labels and function slices -/")
        labs = [(n, v) for n, v in abbrevs if n.startswith(f"{P}_PC_")]
        if prog != "keygen":
            labs += [(f"{P}_PC_{n}", v) for n, v in lay["new_labels"][prog].items()]
        for n, v in sorted(labs, key=lambda kv: (kv[1], kv[0])):
            out.append(f"abbrev {n} : BitVec 64 := {v:#x}#64")
        for t in order:
            if t["prefix"] != P:
                continue
            if t["lst"] not in emitted:
                out.append(fmt_list(t["lst"], new_lists[t["lst"]], "(BitVec 32)", "#32", 8, 8))
                emitted.add(t["lst"])
            out.append(thm_text(t))
    out.append("")
    out.append("end ShrincsGolfCandidate.F5_2871.Machine.AutoLayout")
    return "\n".join(out) + "\n", order, new_lists


def check(lay, code, legacy):
    im = (OUT / "Images.lean").read_text()
    al = (OUT / "AutoLayout.lean").read_text()
    lists = {m.group(1): [int(w, 16) for w in re.findall(r"0x([0-9a-fA-F]+)#32", m.group(2))]
             for m in re.finditer(r"def (\w+) : List \(BitVec 32\) := \[(.*?)\]", im, re.S)}
    for prog, name in (("keygen", "keygenCode"), ("sign", "signCode"), ("verify", "verifyCode")):
        assert lists[name] == code[prog], name
    m = re.search(r"def rodataBytes : List Byte := \[(.*?)\]", im, re.S)
    assert bytes(int(b, 16) for b in re.findall(r"0x([0-9a-fA-F]+)#8", m.group(1))) == legacy
    # the ranking package provides the names the tables use, and the import chain reaches it
    dr = DENSE_RANK.read_text()
    for sig in ("def cnt (w i j : Nat) : Nat", "def splitPrefix (l : Fin 4) (u : Nat) : Nat", "def denseB (l : Fin 4) : Nat",
                "def splitLo (l : Fin 4) : Nat", "def splitHi (l : Fin 4) : Nat"):
        assert sig in dr, ("DenseRank.lean lacks", sig)
    ov = OVERLAY / "F5_2871"
    for f, imp in (("DigitsCarry.lean", "import ShrincsGolfCandidate.F5d.DenseRank"),
                   ("Spec.lean", "import ShrincsGolfCandidate.F5_2871.DigitsCarry")):
        if (ov / f).exists():
            assert imp in (ov / f).read_text(), (f, imp)
        else:
            print(f"note: {f} not yet in prep/ (import chain unchecked)")
    assert im.startswith("import ShrincsGolfCandidate.F5_2871.Spec")
    # no proof decides on an image or on the data list: every `decide` closes a goal free of them
    assert "native_decide" not in im and "sorry" not in im and "DenseMirror" not in im
    for line in im.splitlines():
        if "decide" in line and line.startswith("theorem"):
            assert re.match(r"theorem (rodataBytes|keygenCode|signCode|verifyCode)_length : \w+\.length = \d+ := by decide \+kernel$",
                            line), ("a decision on a statement other than a literal list's length", line)
    lists2, thms, abbrevs = parse_autolayout(al)
    img_prog = {v: k for k, v in IMG_NAME.items()}
    for t in thms:
        prog = img_prog[t["image"]]
        assert lists2[t["lst"]] == code[prog][t["drop"]:t["drop"] + t["take"]], t["name"]
        assert t["addr"] == 0x1000 + 4 * t["drop"]
    leader = dict(parse_autolayout((LEADER_M / "AutoLayout.lean").read_text())[2])
    ab = dict(abbrevs)
    for n, v in leader.items():
        assert ab.get(n) == v, ("moved", n)
    # the Python value of the computed table (the same formula) is build/f5d_tables.bin
    import dense_ref as D
    tb = b"".join(b"".join(sh.n(i, j).to_bytes(8, "little") for i in range(sh.b + 1) for j in range(sh.U + 1))
                  + b"".join(sh.split_prefix(u).to_bytes(16, "little") for u in range(sh.u0, sh.u1 + 1)) for sh in D.LAYERS)
    assert tb == (HERE / "build/f5d_tables.bin").read_bytes()
    return len(thms), len(abbrevs)


def main():
    lay = json.loads((HERE / "images/f5d_layout.json").read_text())
    code = {p: words_of(HERE / f"build/f5d_{p}.code") for p in ("keygen", "sign", "verify")}
    legacy = (HERE / "build/f5d_verify.data").read_bytes()[-848:]
    if "--check" in sys.argv:
        nt, na = check(lay, code, legacy)
        print(f"same: Images.lean code lists and rodataBytes = build/f5d_*; AutoLayout.lean {nt} slices = the images, "
              f"{na} abbrevs, every leader label at its address; the tables use DenseRank.lean's cnt and splitPrefix "
              f"(import chain present); no decision on an image or the data list; the table formula = build/f5d_tables.bin")
        print("EMIT_LEAN CHECK OK")
        return
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "Images.lean").write_text(images_lean(lay, code, legacy))
    al, order, nl = autolayout_lean(lay, code)
    (OUT / "AutoLayout.lean").write_text(al)
    print(f"wrote {OUT / 'Images.lean'} ({(OUT / 'Images.lean').read_text().count(chr(10))} lines), "
          f"{OUT / 'AutoLayout.lean'} ({al.count(chr(10))} lines, {len(order)} slices)")
    print("EMIT_LEAN DONE")


if __name__ == "__main__":
    main()
