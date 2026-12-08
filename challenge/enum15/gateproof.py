"""Bind gate theorems to the complete emitted instruction array and pinned official instruction semantics."""
import argparse
import hashlib
import json
import os
import re
import struct
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT/"bgs37/compact190"))
import machine as pinned
sys.path.pop(0)
NS="ShrincsGolfCandidate.Enum15"

def sha(b):
    return hashlib.sha256(b).hexdigest()

def run(dev=False):
    lean=ROOT/".cache/lean-mini/bin/lean"
    version=subprocess.check_output([lean,"--version"],text=True).strip()
    assert "819816b2" in version
    base,steps,pins=pinned.trusted()
    lock=json.loads((ROOT/"sources/PROMOTION-2892-338.json").read_text())
    archive=ROOT/"sources"/lock["archive"]
    assert sha(archive.read_bytes())==lock["archive_sha256"]
    with tarfile.open(archive) as comp,tarfile.open(pinned.ARCHIVE) as orig:
        contract={}
        for f in ("ShrincsGolf/Riscv.lean","ShrincsGolf/Parameters.lean","ShrincsGolf/Programs.lean",
                  "ShrincsGolf/Statements.lean","lake-manifest.json"):
            a,b=pinned.get(comp,f),pinned.get(orig,f)
            assert a==b
            contract[f]=sha(a)
        step=pinned.decl(pinned.get(comp,"Bgs4/Machine/Rv.lean").decode(),"Steps")
        assert sha(step.encode())==pins["Bgs4/Machine/Rv:Steps"]
    manifest=json.loads((HERE/"images/manifest.json").read_text())
    code=(HERE/"images/unrank.code").read_bytes()
    data=(HERE/"images/unrank.data").read_bytes()
    assert sha(code)==manifest["code_sha256"] and sha(data)==manifest["data_sha256"]
    words=struct.unpack("<%dI"%(len(code)//4),code)
    arr=",".join(f"0x{x:08x}#32" for x in words)
    fetch="import ShrincsGolf.Riscv\nnamespace "+NS+"\nopen RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv\nset_option maxRecDepth 8192\n"
    fetch+=f"def allCode : List (BitVec 32) := [{arr}]\ndef component (data : List Byte) : Image := ⟨allCode,data⟩\n"
    ops=("SLLI .x14 .x11 49#6","LUI .x15 8#20","SRLI .x14 .x14 49#6","BEQ .x12 .x15 16#13",
         "BEQ .x12 .x14 12#13","ADDI .x10 .x0 0#12","JALR .x0 .x1 0#12")
    for i,op in enumerate(ops,73):
        fetch+=f"theorem gate_fetch_{i} (data : List Byte) (s : MachineState) (p : s.pc={4096+4*i}#64) : fetch (component data) s=some (.base (.{op})) := by unfold fetch;rw [p];rfl\n"
    fetch+="end "+NS+"\n"
    units={NS+".Steps":steps.replace(pinned.N,NS),NS+".GateFetch":fetch,NS+".Gate":(HERE/"Gate.lean").read_text()}
    checked={}
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as tmp:
        d=Path(tmp)
        # Only development checks can use the earlier semantics build. Receipts always build from fresh source.
        path=str(d)+(":"+str(ROOT/".cache/ss-digits-work") if dev else "")
        for name,body in (({} if dev else base)|units).items():
            names=re.findall(r"^theorem (\w+)",body,re.M) if name in units else []
            f=d/(name.replace(".","/")+".lean");f.parent.mkdir(parents=True,exist_ok=True)
            tail="\nset_option format.width 800\n"+"".join("#print axioms "+NS+"."+t+"\n" for t in names)
            f.write_text(body+tail)
            p=subprocess.run([lean,"-j1","-M540","-R",str(d),"-o",f.with_suffix(".olean"),f],
                             capture_output=True,text=True,env=dict(os.environ,LEAN_PATH=path),timeout=38)
            if p.returncode or p.stderr or ("warning:" in p.stdout and not name.startswith("RiscvZkvm.")):
                raise RuntimeError(name+"\n"+(p.stdout+p.stderr).replace(str(d)+"/","")[:4300])
            for t in names:
                a=re.findall(re.escape("'"+NS+"."+t+"'")+r" (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",p.stdout)
                assert len(a)==1,t
                axs=[x.strip() for x in a[0].split(",") if x]
                assert set(axs)<={"propext","Classical.choice","Quot.sound"}
                checked[t]=axs
    return dict(command="python3 -B enum15/gateproof.py",compiler=version,parent_revision=lock["promoted"],
                parent_archive_sha256=lock["archive_sha256"],contract_sources_sha256=contract,
                rv_semantics_archive_sha256=pinned.RVD,official_step_declarations_sha256=pins,
                modules_sha256={n:sha(b.encode()) for n,b in (base|units).items()},
                verifier_component_code_sha256=sha(code),verifier_component_data_sha256=sha(data),
                source_sha256={k:sha((HERE/k).read_bytes()) for k in ("Gate.lean","gateproof.py")},
                literal_pc_range="0x1124 through 0x113c",embedded_word_count=len(words),checked_declarations=checked,
                scope="Given entry into the target gate, arbitrary registers/memory/data: public mode continues in 4 cycles, a matching target in 5, a mismatched target returns zero in 7. No full decoder or scheme refinement.",official_checker=False,official_score=None)

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    grp=ap.add_mutually_exclusive_group()
    grp.add_argument("--development",action="store_true")
    grp.add_argument("--record",action="store_true")
    a=ap.parse_args()
    r=run(a.development)
    dest=HERE/"machine.json"
    if a.record:dest.write_text(json.dumps(r,indent=2)+"\n")
    elif not a.development:assert json.loads(dest.read_text())==r
    print(len(r["checked_declarations"]),"kernel-checked machine declarations from",r["embedded_word_count"],"exact words")
