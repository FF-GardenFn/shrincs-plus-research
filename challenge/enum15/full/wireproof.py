"""Native kernel replay of the Enum15 payload/bitstring bijection and both exact signed byte strings."""
import argparse
import hashlib
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

from reference import RAD, fields, raw_width

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NS = "ShrincsGolfCandidate.Enum15.Full"
ALLOW = {"propext", "Quot.sound", "Classical.choice"}
BASE = "9916d240a002cb69b3939f12ecd8c21828305a22"

def sha(buf):
    return hashlib.sha256(buf).hexdigest()

def compile_unit(lean, directory, name, body, ns=NS, libpath=None):
    theorems = re.findall(r"^theorem (\w+)", body, re.M) if name == "Canonical" or name.startswith(NS + ".") or name.startswith("Signed") else []
    tail = "\nset_option format.width 800\n" + "".join(f"#print axioms {ns}.{t}\n" for t in theorems)
    path = directory / (name.replace(".", "/") + ".lean")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(body + tail)
    p = subprocess.run([lean, "-j1", "-M540", "-R", directory, "-o", path.with_suffix(".olean"), path],
                       timeout=38, text=True, capture_output=True,
                       env=dict(os.environ, LEAN_PATH=str(directory) if libpath is None else libpath))
    if p.returncode or p.stderr or ("warning:" in p.stdout and not name.startswith("RiscvZkvm.")):
        raise RuntimeError(name + ": " + (p.stdout + p.stderr)[:2500])
    axioms = {}
    for t in theorems:
        pat = re.escape(f"'{ns}.{t}'") + r" (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
        m = re.findall(pat, p.stdout)
        assert len(m) == 1, t
        axioms[t] = [x.strip() for x in m[0].split(",") if x]
        assert set(axioms[t]) <= ALLOW, (t, axioms[t])
    return sha((body + tail).encode()), axioms

def fixture(name, sig):
    c, nodes = fields(sig)
    parity = c[0]%2 + 2*(c[1]%2)
    hi = [c[0]//2,c[1]//2,c[2],c[3]]
    lo = []
    for i, node in enumerate(nodes):
        lo.append(node % 2**raw_width(i))
        if i != 12:
            hi.append(node >> (122 if 12<i<141 else 121))
    assert len(hi)==184 and len(lo)==181 and all(x<r for x,r in zip(hi,RAD+(141,)*12+(67,)*168,strict=True))
    wire = int.from_bytes(sig, "little")
    # Independent expected field lists above; Lean unpacks the actual complete signature literal.
    return f"""import Canonical
namespace {NS}
set_option maxRecDepth 4096
set_option exponentiation.threshold 24000
def {name}Wire : BitVec 23128 := 0x{wire:x}#23128
theorem {name}_canonical : ∃ p, read {name}Wire = some p :=
  (canonical_iff _).2 (by decide +kernel)
theorem {name}_fields :
    (read {name}Wire).map fieldValues = some ({parity}, {lo}, {hi}) := by decide +kernel
end {NS}
"""

def run():
    lean = ROOT/".cache/lean-mini/bin/lean"
    version = subprocess.check_output([lean,"--version"],text=True).strip()
    assert "819816b2" in version
    actual = json.loads((HERE/"vectors/receipt.json").read_bytes())
    sources = {"Canonical": (HERE/"Canonical.lean").read_text()}
    vectors = {}
    for name in ("ascending","tagged"):
        sig = (HERE/"vectors"/(name+".sig")).read_bytes()
        vectors[name]=sha(sig)
        v=actual["vectors"][name]
        assert len(sig)==v["signature_bytes"]==2891 and vectors[name]==v["signature_sha256"]
        sources["Signed"+name.title()] = fixture(name,sig)
    hashes,checked = {},{}
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as td:
        for key,src in sources.items():
            digest,axs=compile_unit(lean,Path(td),key,src)
            hashes[key]=digest
            checked.update(axs)
    return dict(command="python3 -B enum15/full/wireproof.py", compiler=version, native_arguments=["-j1","-M540","-R","<fresh-dir>","-o","<module>.olean","<module>.lean"],
                signed_image_revision=BASE, public_parent_revision=actual["parent_revision"],
                source_sha256={k:sha((HERE/k).read_bytes()) for k in ("Canonical.lean","wireproof.py","reference.py","images/manifest.json","vectors/receipt.json")},
                generated_modules_sha256=hashes,signature_sha256=vectors,checked_declarations=checked,
                scope="Two-sided partial inverse for the 23,128-bit mathematical wire (raw fields, bounded mixed digits and two parities), exact valid range and all projected fields of each stored signature. Does not refine the RISC-V codec, prove signatures secure, or certify machine bounds.",
                official_checker=False,official_score=None)

if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--record",action="store_true");args=ap.parse_args()
    r=run();dest=HERE/"wire-kernel.json"
    if args.record:dest.write_text(json.dumps(r,indent=2)+"\n")
    else:assert json.loads(dest.read_text())==r
    print(len(r["checked_declarations"]), "declarations checked; both saved signatures decoded field by field")
