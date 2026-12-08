"""Prove extraction/reconstruction on exact word arrays of the complete Enum15 RV64IM images."""
import argparse
from contextlib import nullcontext
import re
import json
import struct
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path

from wireproof import BASE,HERE,ROOT,NS,compile_unit,sha
sys.path.insert(0,str(ROOT/"bgs37/compact190"))
import machine as pinned
sys.path.pop(0)

SITES={
    "sign":(0x13a0,("SLLI .x22 .x15 7#6","SRLI .x22 .x22 49#6","JAL .x0 24#21")),
    "verify":(0x14d8,("SLLI .x28 .x16 57#6","SLLI .x29 .x30 42#6","OR .x15 .x15 .x28",
                      "OR .x15 .x15 .x29","ADDI .x16 .x0 0#12","JAL .x0 28#21"))}

def fetch_modules(manifest):
    units,images,imports={},{},[]
    header=f"namespace {NS}\nopen RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv\nset_option maxRecDepth 8192\n"
    def unit(key,deps,src):
        units[NS+"."+key]="".join("import "+d+"\n" for d in deps)+header+src+"end "+NS+"\n"
    def literal(k,ws):
        return f"def {k} : List (BitVec 32) := ["+",".join(f"0x{x:08x}#32" for x in ws)+f"]\n@[simp] theorem {k}_len : {k}.length={len(ws)} := rfl\n"
    def concat(k,pieces,length):
        if len(pieces)==1:
            return f"def {k} := {pieces[0]}\n@[simp] theorem {k}_len : {k}.length={length} := {pieces[0]}_len\n"
        expr=pieces[-1]
        for nm in reversed(pieces[:-1]):expr=f"({nm} ++ {expr})"
        return f"def {k} := "+expr+f"\n@[simp] theorem {k}_len : {k}.length = {length} := by simp only [{k},List.length_append,"+",".join(x+"_len" for x in pieces)+"]\n"
    for role,im in manifest["images"].items():
        code=(HERE/"images"/(role+".code")).read_bytes();data=(HERE/"images"/(role+".data")).read_bytes()
        assert (len(code),sha(code),len(data),sha(data))==(im["code_bytes"],im["code_sha256"],im["data_bytes"],im["data_sha256"])
        ws=struct.unpack(f"<{len(code)//4}I",code)
        images[role]={"words":len(ws),"code_sha256":sha(code),"data_bytes":len(data),"data_sha256":sha(data)}
        rt=role.title();head=role+"Head";deps=["ShrincsGolf.Riscv"]
        end=len(ws) if role not in SITES else (SITES[role][0]-4096)//4+len(SITES[role][1])
        unit(rt+"Head",deps,literal(head,ws[:end]))
        deps=[NS+"."+rt+"Head"];names=[head]
        for group,at in enumerate(range(end,len(ws),384)):
            groupname=role+"Group"+str(group);names.append(groupname)
            body="";chunks=[];stop=min(at+384,len(ws))
            for i in range(at,stop,64):
                chunk=role+"Words"+str(i);chunks.append(chunk);body+=literal(chunk,ws[i:min(i+64,stop)])
            unit(rt+"Group"+str(group),["ShrincsGolf.Riscv"],body+concat(groupname,chunks,stop-at))
            deps.append(NS+"."+rt+"Group"+str(group))
        body=concat(role+"Code",names,len(ws)) if len(names)>1 else f"def {role}Code := {head}\n@[simp] theorem {role}Code_len : {role}Code.length = {len(ws)} := {head}_len\n"
        body+=f"def {role}Image (d : List Byte) : Image := ⟨{role}Code,d⟩\n"
        body+=f"theorem {role}_image_bytes (d : List Byte) (h : d.length={len(data)}) : ({role}Image d).byteSize = {len(code)+len(data)} := by change 4*{role}Code.length+d.length=_; rw [{role}Code_len,h]\n"
        if role in SITES:
            pc,ops=SITES[role]
            for j,op in enumerate(ops):
                i=(pc-4096)//4+j
                body+=f"""theorem fetch{rt}{j} (d : List Byte) (s : MachineState) (pc : s.pc={pc+4*j}#64) : fetch ({role}Image d) s = some (.base (.{op})) := by
  have h : {i} < {head}.length := by rw [{head}_len]; decide
  have cell : {role}Code[{i}]? = some 0x{ws[i]:08x}#32 := by
    unfold {role}Code
    rw [List.getElem?_append_left h]
    rfl
  unfold fetch
  rw [pc]
  change (match {role}Code[{i}]? with | some w => decodeInstruction w | none => none) = _
  rw [cell]; rfl
"""
        unit(rt+"Image",deps,body);imports.append(NS+"."+rt+"Image")
    unit("CarryFetch",imports,"""theorem complete_image_bytes (dk ds dv : List Byte) (hk : dk.length=0) (hs : ds.length=621488) (hv : dv.length=621488) :
    (keygenImage dk).byteSize+(signImage ds).byteSize+(verifyImage dv).byteSize = 1260560 := by
  rw [keygen_image_bytes dk hk,sign_image_bytes ds hs,verify_image_bytes dv hv]
""")
    return units,images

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
            b=pinned.get(comp,f);assert b==pinned.get(orig,f);contract[f]=sha(b)
        st=pinned.decl(pinned.get(comp,"Bgs4/Machine/Rv.lean").decode(),"Steps")
        assert sha(st.encode())==pins["Bgs4/Machine/Rv:Steps"]
    manifest=json.loads((HERE/"images/manifest.json").read_text())
    fetch,images=fetch_modules(manifest)
    units={NS+".Steps":steps.replace(pinned.N,NS),**fetch,NS+".CarryMachine":(HERE/"CarryMachine.lean").read_text()}
    hashes,checked={},{}
    # The development cache only shortens iterations; recorded receipts always use a fresh directory.
    devdir=ROOT/".cache/enum15-carry-dev"
    if dev:devdir.mkdir(exist_ok=True)
    context=nullcontext(devdir) if dev else tempfile.TemporaryDirectory(dir=ROOT/".cache")
    with context as td:
        d=Path(td);libpath=str(d)+(":"+str(ROOT/".cache/ss-digits-work") if dev else "")
        for mod,src in (({} if dev else base)|units).items():
            deps=[hashes[x] for x in re.findall(r"^import ([.\w]+)",src,re.M) if x in hashes]
            key=sha(json.dumps([version,src,deps,sha((HERE/"wireproof.py").read_bytes())]).encode())
            obj=d/(mod.replace(".","/")+".olean");stamp=d/(mod+".dev.json")
            if dev and obj.is_file() and stamp.is_file() and (cache:=json.loads(stamp.read_text()))["key"]==key:
                dig,ax=cache["hash"],cache["checked"]
            else:
                dig,ax=compile_unit(lean,d,mod,src,libpath=libpath)
                if dev:stamp.write_text(json.dumps(dict(key=key,hash=dig,checked=ax)))
            hashes[mod]=dig;checked.update(ax)
    return dict(command="python3 -B enum15/full/carryproof.py",compiler=version,
                native_arguments=["-j1","-M540","-R","<fresh-dir>","-o","<module>.olean","<module>.lean"],
                signed_image_revision=BASE,parent_revision=lock["promoted"],parent_archive_sha256=lock["archive_sha256"],
                contract_sources_sha256=contract,rv_semantics_archive_sha256=pinned.RVD,official_step_declarations_sha256=pins,
                images=images,source_sha256={k:sha((HERE/k).read_bytes()) for k in ("CarryMachine.lean","carryproof.py","wireproof.py","images/manifest.json")},
                generated_modules_sha256=hashes,checked_declarations=checked,
                scope="Exact full image code, arbitrary data; the saved data hashes and lengths instantiate the size lemma. On entry at the two stated PCs, the signer extracts bits 42..56 of the upper limb in three cycles; the verifier restores the 128-bit sibling from its register fields in six, leaving memory unchanged. Entry conditions and paths into and out of these blocks are not established.",
                official_checker=False,official_score=None)

if __name__=="__main__":
    ap=argparse.ArgumentParser();g=ap.add_mutually_exclusive_group();g.add_argument("--record",action="store_true");g.add_argument("--development",action="store_true")
    a=ap.parse_args();r=run(a.development);dest=HERE/"carry-kernel.json"
    if a.record:dest.write_text(json.dumps(r,indent=2)+"\n")
    elif not a.development:assert json.loads(dest.read_text())==r
    print(len(r["checked_declarations"]),"declarations checked on the three complete program arrays")
