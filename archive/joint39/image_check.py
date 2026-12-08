"""Compile the actual admission/price declarations, and separately run the unchanged source policy."""
import argparse, json, os, re, struct, subprocess, sys, tarfile, tempfile
from pathlib import Path
from codec import ROOT,HERE,REV
from build import digest,ARCHIVE,ARCHIVE_SHA
from prove import N, TAIL, nums
sys.path.insert(0,str(ROOT/"wct"))
from source import get,decl

RV=ROOT/"sources/riscv-4634e41.tar.gz"
RV_SHA="6f717244e7d67bef46e0424664e37520a3c03c627308d897c06eebaa81cd9e06"
def image_modules(namespace=N, files=HERE/"images"):
    mods={}
    ds=[(files/(m+".data")).read_bytes() for m in ("keygen","sign","verify")]
    assert ds[0]==ds[1]==ds[2]
    def module(name,imports,body):
        mods[namespace+"."+name]="\n".join(["import "+i for i in imports]+["namespace "+namespace,"open ShrincsGolf ShrincsGolf.Riscv","noncomputable section",
            "set_option maxRecDepth 8192","set_option maxHeartbeats 1000000",*body,"end","end "+namespace])+"\n"
    def literal(xs):return "[\n"+",\n".join("  "+", ".join(xs[k:k+12])for k in range(0,len(xs),12))+"\n]"
    module("Price",["ShrincsGolf.Riscv"],["def priced (x : BitVec 32) : Bool := match decodeInstruction x with\n  | none => false\n  | some i => instructionCycles i == (if (x.toNat%128==51 || x.toNat%128==59) && x.toNat/2^25==1 then 4 else 1)"])
    def chunks(name,kind,values,price):
        names=[];imports=[]
        for i in range(0,len(values),64):
            v=name+str(i//64);mod=v[0].upper()+v[1:];names.append(v);imports.append(namespace+"."+mod)
            body=[f"def {v} : List {kind} := "+literal(values[i:i+64])]
            if price:body.append(f"theorem {v}_price : {v}.all priced = true := by decide")
            module(mod,[namespace+".Price"],body)
        return names,imports
    ds_names,ds_imp=chunks("dataPart","Byte",list(map(str,ds[0])),False)
    module("Data",ds_imp,["def commonData : List Byte := "+" ++ ".join(ds_names),"theorem common_length : commonData.length = 928 := by decide"])
    for n in ("keygen","sign","verify"):
        b=(files/(n+".code")).read_bytes();w=struct.unpack(f"<{len(b)//4}I",b)
        ch,imports=chunks(n+"Part","(BitVec 32)",[f"0x{x:08x}#32" for x in w],True)
        module(n.capitalize(),[namespace+".Data",*imports],["def "+n+"Raw : List (BitVec 32) := "+" ++ ".join(ch),
            f"def {n} : Image := ⟨{n}Raw,commonData⟩",
            f"theorem {n}_prices : {n}.code.all priced = true := by simp only [{n},{n}Raw,List.all_append,Bool.true_and,"+",".join(x+"_price" for x in ch)+"]",
            f"theorem {n}_raw_length : {n}Raw.length = {len(w)} := by decide",
            f"theorem {n}_bytes : {n}.byteSize = {len(b)+len(ds[0])} := by change 4*{n}Raw.length+commonData.length = _; rw [{n}_raw_length,common_length]"])
    module("Images",[namespace+"."+v for v in ("Keygen","Sign","Verify")],[])
    return mods

def trusted(archive=ARCHIVE, archive_sha=ARCHIVE_SHA):
    assert digest(RV.read_bytes())==RV_SHA and digest(archive.read_bytes())==archive_sha
    units={};pieces={}
    with tarfile.open(RV) as tf:
        def dep(n):
            if n in units:return
            v=get(tf,n.replace(".","/")+".lean").decode()
            for q in re.findall(r"^(?:public |meta |public meta )?import (RiscvZkvm[.\w]+)",v,re.M):dep(q)
            units[n]=v
        dep("RiscvZkvm.Interpreter.Decode")
    with tarfile.open(archive) as tf:
        def ds(file,names):
            full=get(tf,"ShrincsGolf/"+file+".lean").decode();body=""
            for n in names.split():
                v=decl(full,n);pieces[file+":"+n]=digest(v.encode());body+=v
            return body
        units["ShrincsGolf.Parameters"]="namespace ShrincsGolf\n"+ds("Parameters","Byte Bytes MEMORY_BYTES MAX_PROGRAM_BYTES MAX_SIGNATURE_BYTES VERIFICATION_CYCLES_PER_BYTE Program Sizes Layout Sizes.Valid")+"end ShrincsGolf\n"
        units["ShrincsGolf.Riscv"]="import RiscvZkvm.Interpreter.Decode\nimport ShrincsGolf.Parameters\nnamespace ShrincsGolf.Riscv\nopen RiscvZkvm.Rv64 RiscvZkvm.Interpreter\n"+ds("Riscv","Image Image.byteSize WordOp Instruction decodeInstruction instructionCycles dataBase layoutBuffers DisjointBuffers LayoutValid Image.Valid")+"end ShrincsGolf.Riscv\n"
        units["ShrincsGolf.Statements"]="import ShrincsGolf.Riscv\nnamespace ShrincsGolf\n"+ds("Programs","Submission")+ds("Statements","Submission.Admission")+"end ShrincsGolf\n"
    return units,pieces
def check(lean):
    ims=image_modules();sub=(HERE/"Submission.lean").read_text()
    u,parts=trusted();u.update(ims);u[N+".Submission"]=sub
    tool=subprocess.check_output([lean,"--version"],text=True).strip();assert "819816b2" in tool
    facts={}
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as tmp:
        for module,source in u.items():
            f=Path(tmp)/(module.replace(".","/")+".lean");f.parent.mkdir(parents=True,exist_ok=True)
            names=re.findall(r"^theorem (\w+)",source,re.M) if module.startswith(N+".") else []
            f.write_text(source+"\nset_option format.width 600\n"+"".join("#print axioms "+N+"."+n+"\n" for n in names))
            r=subprocess.run([lean,"-j1","-M540","-R",tmp,"-o",str(f.with_suffix(".olean")),str(f)],env=dict(os.environ,LEAN_PATH=tmp),capture_output=True,text=True,timeout=38)
            if r.returncode or r.stderr or ("warning:" in r.stdout and not module.startswith("RiscvZkvm.")):raise RuntimeError(module+"\n"+(r.stdout+r.stderr)[:2000])
            for n in names:
                expr=re.escape("'"+N+"."+n+"'")+r" (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
                hits=list(re.finditer(expr,r.stdout));assert len(hits)==1,(n,r.stdout)
                ds=hits[0].group(1);v=[] if ds is None else [k.strip() for k in ds.split(",")]
                assert set(v)<={"propext","Quot.sound","Classical.choice"};facts[n]=v
        # Safe standalone packet. Certificate intentionally absent until all eight fields exist.
        packet=Path(tmp)/"candidate";packet.mkdir()
        files={**ims,N+".Submission":sub,TAIL:(ROOT/"wct43/Tail.lean").read_text(),N+".Wire":(HERE/"Wire.lean").read_text(),N+".Bounds":(HERE/"Bounds.lean").read_text(),N+".Numbers":nums(),
               "Solution":"import "+N+".Submission\nimport "+N+".Numbers\nnamespace ShrincsGolf.Challenge\ndef submission : ShrincsGolf.Submission := "+N+".submission\nend ShrincsGolf.Challenge\n"}
        for n,b in files.items():
            f=packet/(n.replace(".","/")+".lean");f.parent.mkdir(parents=True,exist_ok=True);f.write_text(b)
        claim=dict(S=3311,A=9316,C=662200,layout=dict(message=0,secret_key=32,public_key=64,signature=2048));(packet/"claim.json").write_text(json.dumps(claim))
        # Copy the unmodified policy and its own module from the pinned archive. No Linux driver invocation.
        with tarfile.open(ARCHIVE) as tf:
            for path in ("verifier/check_submission.py","verifier/promotion.py"):
                f=Path(tmp)/path;f.parent.mkdir(exist_ok=True);f.write_bytes(get(tf,path))
        policy=Path(tmp)/"verifier/check_submission.py"
        rr=subprocess.run([sys.executable,"-B",str(policy),str(packet)],text=True,capture_output=True,check=True)
        report=json.loads(rr.stdout);assert report["ok"] and not report["errors"] and report["claim"]==claim
    return dict(parent=REV,rv_archive_sha256=RV_SHA,official_checker=False,certificate_export=False,driver_attempted=False,
                command="python3 -B joint39/image_check.py --receipt joint39/admission.json",compiler=tool,theorems=facts,
                modules_sha256={k:digest(v.encode()) for k,v in u.items()},unchanged_declarations_sha256=parts,
                admitted_image_words=197+772+664,source_policy=report,source_policy_exit=0,
                scope="Actual admission, fixed sizes/layout and ordinary instruction prices, including every code and data byte. cycle_limit is an inequality on the declared bound; it does not prove execution meets it.")
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--lean",type=Path,default=ROOT/".cache/lean-mini/bin/lean");p.add_argument("--receipt",type=Path)
    a=p.parse_args();r=check(str(a.lean.resolve()))
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+"\n")
    print(json.dumps(dict(words=r["admitted_image_words"],theorems=len(r["theorems"]),source_policy=r["source_policy"]["ok"],official_checker=False)))
