"""Replay the ten restore_match instruction words from the frozen, fully signed Match15 image."""
import argparse
import json
import re
import struct
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "enum15/full"))
import carryproof
from wireproof import compile_unit, sha

pinned = carryproof.pinned
N = "ShrincsGolfCandidate.Enum15.Full.Match15"
BASE = "7f61f422430422183babfc06ce4e3597ef71b849"
CODE = "9d56ac86e7a059755ef8cf029f3c42c0f4c1c7509898de9627d6c426661a5ffa"
DATA = "24ff740f8be87bfa5cf14ae34ac9b8ff3e96e707276fe46e043343c97c4a4262"
CALL, ENTRY = 0x2438, 0x2a70
OPS = {
    CALL: ".JAL .x1 1592#21", ENTRY: ".ADDI .x5 .x0 3#12",
    0x2a74: ".BNE .x9 .x5 24#13", 0x2a78: ".ADDI .x5 .x0 8#12",
    0x2a7c: ".BNE .x22 .x5 16#13", 0x2a80: ".LUI .x5 0x7fff0#20",
    0x2a84: ".AND .x5 .x28 .x5", 0x2a88: ".OR .x14 .x14 .x5",
    0x2a8c: ".ADDI .x5 .x19 0xfff#12", 0x2a90: ".JALR .x0 .x1 0#12",
}


def module(imports, body):
    return ("".join(f"import {i}\n" for i in imports) + f"namespace {N}\n"
            + "open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv\nset_option maxRecDepth 8192\n"
            + body + f"\nend {N}\n")


def literal(name, words):
    return f"def {name} : List (BitVec 32) := [" + ",".join(f"0x{w:08x}#32" for w in words) + "]\n"


def word_units(code):
    words = struct.unpack(f"<{len(code)//4}I", code)
    idx = lambda pc: (pc - 4096) // 4
    assert len(words) == idx(max(OPS)) + 1
    units = {}
    for name, region in (("front", words[:idx(CALL)]), ("middle", words[idx(CALL)+1:idx(ENTRY)])):
        names, body = [], ""
        for i in range(0, len(region), 60):
            key = f"{name}{i}"
            names.append(key)
            chunk = region[i:i+60]
            body += literal(key, chunk) + f"private theorem {key}_length : {key}.length = {len(chunk)} := rfl\n"
        join = name+"Join"
        body += (f"private theorem {join} {{a b : List (BitVec 32)}} {{m n : Nat}} (ha : a.length=m) (hb : b.length=n) :\n"
                 "    (a++b).length=m+n := by rw [List.length_append, ha, hb]\n")
        def tree(xs, proof):
            if len(xs) == 1:
                return xs[0] + ("_length" if proof else "")
            m = len(xs)//2
            a, b = tree(xs[:m], proof), tree(xs[m:], proof)
            return f"({join} {a} {b})" if proof else f"({a} ++ {b})"
        body += f"def {name} := {tree(names, False)}\n"
        body += f"theorem {name}_length : {name}.length = {len(region)} := {tree(names, True)}\n"
        units[N+"."+name.title()] = module(["ShrincsGolf.Riscv"], body)
    body = literal("callWord", words[idx(CALL):idx(CALL)+1]) + literal("restoreWords", words[idx(ENTRY):])
    body += ("def prefixWords := front ++ (callWord ++ middle)\n"
             f"theorem prefix_length : prefixWords.length = {idx(ENTRY)} := by\n"
             "  simp only [prefixWords, List.length_append, front_length, middle_length]; rfl\n"
             "def verifyImage (data : List Byte) : Image := ⟨prefixWords ++ restoreWords, data⟩\n")
    for pc, op in OPS.items():
        i = idx(pc)
        body += (f"theorem fetch_{pc:x} (data : List Byte) (s : MachineState) (hp : s.pc = 0x{pc:x}#64) :\n"
                 f"    fetch (verifyImage data) s = some (.base ({op})) := by\n"
                 f"  have cell : (verifyImage data).code[{i}]? = some 0x{words[i]:08x}#32 := by\n"
                 f"    change (prefixWords ++ restoreWords)[{i}]? = _\n")
        if pc == CALL:
            body += (f"    rw [List.getElem?_append_left (by rw [prefix_length]; decide : {i} < prefixWords.length)]\n"
                     f"    change (front ++ (callWord ++ middle))[{i}]? = _\n"
                     f"    rw [List.getElem?_append_right (by rw [front_length]; decide : front.length ≤ {i}), front_length]\n")
        else:
            body += f"    rw [List.getElem?_append_right (by rw [prefix_length]; decide : prefixWords.length ≤ {i}), prefix_length]\n"
        body += ("    rfl\n  unfold fetch\n  rw [hp]\n"
                 f"  change (match (verifyImage data).code[{i}]? with | some w => decodeInstruction w | none => none) = _\n"
                 "  rw [cell]; rfl\n")
    units[N+".Fetch"] = module([N+".Front", N+".Middle"], body)
    return units


def run(dev=False):
    lean = ROOT / ".cache/lean-mini/bin/lean"
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    assert "819816b2" in version and "4.33.1" in version
    code = (HERE/"images/verify.code").read_bytes()
    data = (HERE/"images/verify.data").read_bytes()
    im = json.loads((HERE/"images/manifest.json").read_bytes())["images"]["verify"]
    assert sha(code) == CODE == im["code_sha256"] and sha(data) == DATA == im["data_sha256"]
    lock = json.loads((ROOT/"sources/PROMOTION-2888-370.json").read_bytes())
    arc = ROOT/"sources"/lock["archive"]
    assert sha(arc.read_bytes()) == lock["archive_sha256"]
    base, steps, pins = pinned.trusted()
    contract = {}
    with tarfile.open(arc) as a, tarfile.open(pinned.ARCHIVE) as b:
        for path in ("ShrincsGolf/Riscv.lean", "ShrincsGolf/Parameters.lean", "ShrincsGolf/Programs.lean",
                     "ShrincsGolf/Statements.lean", "lake-manifest.json"):
            src = pinned.get(a, path)
            assert src == pinned.get(b, path)
            contract[path] = sha(src)
        assert sha(pinned.decl(pinned.get(a, "Bgs4/Machine/Rv.lean").decode(), "Steps").encode()) == pins["Bgs4/Machine/Rv:Steps"]
    units = {N+".Steps": steps.replace(pinned.N, N), **word_units(code), N+".Restore": (HERE/"Restore.lean").read_text()}

    def build(d):
        hashes, proofs = {}, {}
        for k, body in (({} if dev else base) | units).items():
            deps = [hashes[x] for x in re.findall(r"^import ([.\w]+)", body, re.M) if x in hashes]
            key = sha(json.dumps([version, body, deps, sha((ROOT/"enum15/full/wireproof.py").read_bytes())]).encode())
            mark = d/(k+".dev.json")
            obj = d/(k.replace(".", "/")+".olean")
            if dev and mark.is_file() and obj.is_file() and (old := json.loads(mark.read_bytes()))["key"] == key:
                dig, axs = old["digest"], old["axioms"]
            else:
                dig, axs = compile_unit(lean, d, k, body, ns=N,
                                        libpath=str(d)+":"+str(ROOT/".cache/ss-digits-work") if dev else str(d))
                if dev:
                    mark.write_text(json.dumps(dict(key=key, digest=dig, axioms=axs)))
            hashes[k] = dig
            if k in units:
                proofs.update((N+"."+n, v) for n, v in axs.items())
        return hashes, proofs

    if dev:
        d = ROOT/".cache/match15-rvdev"
        d.mkdir(exist_ok=True)
        hashes, proofs = build(d)
    else:
        with tempfile.TemporaryDirectory(dir=ROOT/".cache") as tmp:
            hashes, proofs = build(Path(tmp))
    return dict(command="python3 -B match15/rvproof.py", compiler=version, signed_image_revision=BASE,
                native_arguments=["-j1", "-M540", "38s per module"], parent_revision=lock["promoted"],
                parent_archive_sha256=lock["archive_sha256"], official_sources_sha256=contract,
                rv_source_archive_sha256=pinned.RVD, pinned_declarations_sha256=pins,
                code_sha256=sha(code), data_sha256=sha(data), fetch_words={
                    hex(pc): f"{struct.unpack_from('<I',code,pc-4096)[0]:08x}" for pc in OPS},
                source_sha256={x: sha((HERE/x).read_bytes()) for x in ("rvproof.py","Restore.lean","images/manifest.json","vectors/receipt.json")},
                driver_sha256=sha((ROOT/"enum15/full/wireproof.py").read_bytes()),
                generated_modules_sha256=hashes, checked_declarations=proofs,
                scope="Actual call and return: 5/7/10 ordinary cycles according to layer/height. All memory and every register except x1,x5,x14 are preserved. A cleared sibling field and matching half-root fields imply exact terminal recovery. No whole-program, keygen distribution or certificate claim.",
                official_checker=False, official_score=None)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--development", action="store_true")
    mode.add_argument("--record", action="store_true")
    args = parser.parse_args()
    result = run(args.development)
    dest = HERE/"restore-kernel.json"
    if args.record:
        dest.write_text(json.dumps(result, indent=2)+"\n")
    elif not args.development:
        assert json.loads(dest.read_bytes()) == result
    print(len(result["checked_declarations"]), "declarations checked on the signed Match15 verifier")
