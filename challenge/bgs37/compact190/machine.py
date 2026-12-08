"""Check the actual image words, TopOps semantic theorems and unchanged organizer source policy."""
import argparse, json, os, re, struct, subprocess, sys, tarfile, tempfile
from pathlib import Path
from design import HERE,ROOT,REV,PIN,ARCHIVE,sha
sys.path.insert(0,str(ROOT/"wct"))
from source import get,decl
sys.path.pop(0)
N="ShrincsGolfCandidate.BgsCompact190";RV=ROOT/"sources/riscv-4634e41.tar.gz"
RVD="6f717244e7d67bef46e0424664e37520a3c03c627308d897c06eebaa81cd9e06"
def trusted():
    assert sha(RV.read_bytes())==RVD and sha(ARCHIVE.read_bytes())==PIN
    units={};pins={}
    def defs(src,area,names):
        ds=[]
        for k in names.split():
            v=decl(src,k);pins[area+":"+k]=sha(v.encode());ds.append(v)
        return "\n".join(ds)
    ns="namespace RiscvZkvm.Rv64\n";end="end RiscvZkvm.Rv64\n"
    with tarfile.open(RV) as t:
        def dep(mod):
            if mod in units:return
            src=get(t,mod.replace(".","/")+".lean").decode()
            for x in re.findall(r"^(?:public |meta |public meta )?import (RiscvZkvm[.\w]+)",src,re.M):dep(x)
            units[mod]=src
        dep("RiscvZkvm.Interpreter.Decode")
        def lib(k):return get(t,"RiscvZkvm/Rv64/"+k+".lean").decode()
        z=lib("ZiskAccel");names=" ".join(re.findall(r"^(?:private )?def ([\w.]+)",z.split("end Accel",1)[0],re.M))
        units["RiscvZkvm.Rv64.ZiskAccel"]="import RiscvZkvm.Rv64.Basic\n"+ns+"namespace Accel\n"+defs(z,"ZiskAccel",names)+"end Accel\nnamespace MachineState\n"+defs(z,"ZiskAccel","csrsWrite execCsrs")+"end MachineState\n"+end
        for k,imp,names in (("Instructions","ZiskAccel","signExtend12 signExtend13 signExtend21 rv64_div rv64_divu rv64_rem rv64_remu rv64_mulh rv64_mulhsu rv64_mulhu"),("Execution","Instructions","execInstrBr"),("StepOn","Execution","memAccess")):
            units["RiscvZkvm.Rv64."+k]="import RiscvZkvm.Rv64."+imp+"\n"+ns+defs(lib(k),k,names)+end
    with tarfile.open(ARCHIVE) as t:
        def org(file,names):return defs(get(t,"ShrincsGolf/"+file+".lean").decode(),file,names)
        units["ShrincsGolf.Parameters"]="namespace ShrincsGolf\n"+org("Parameters","Byte Bytes MEMORY_BYTES MAX_PROGRAM_BYTES MAX_SIGNATURE_BYTES VERIFICATION_CYCLES_PER_BYTE Program Sizes Layout Sizes.Valid")+"end ShrincsGolf\n"
        units["ShrincsGolf.Riscv"]="import RiscvZkvm.Interpreter.Decode\nimport RiscvZkvm.Rv64.StepOn\nimport ShrincsGolf.Parameters\nnamespace ShrincsGolf.Riscv\nopen RiscvZkvm.Rv64 RiscvZkvm.Interpreter\n"+org("Riscv","Image Image.byteSize WordOp Instruction decodeInstruction instructionCycles rangeValid accessValid wordResult memoryArgumentsValid ordinaryStep fetch dataBase layoutBuffers DisjointBuffers LayoutValid Image.Valid")+"end ShrincsGolf.Riscv\n"
        units["ShrincsGolf.Statements"]="import ShrincsGolf.Riscv\nnamespace ShrincsGolf\n"+org("Programs","Submission")+org("Statements","Submission.Admission")+"end ShrincsGolf\n"
        st=defs(get(t,"Bgs4/Machine/Rv.lean").decode(),"Bgs4/Machine/Rv","Steps")
    steps="import ShrincsGolf.Riscv\nnamespace "+N+"\nopen RiscvZkvm.Rv64 ShrincsGolf.Riscv\n"+st+"end "+N+"\n"
    return units,steps,pins
def images():
    mods={};lens={}
    def add(k,imports,body):
        mods[N+"."+k]="".join(f"import {x}\n" for x in imports)+"namespace "+N+"\nopen ShrincsGolf ShrincsGolf.Riscv\nset_option maxRecDepth 8192\nset_option maxHeartbeats 1000000\n"+body+"\nend "+N+"\n"
    add("Price",["ShrincsGolf.Riscv"],"""def priced (x : BitVec 32) : Bool := match decodeInstruction x with
  | none => false
  | some i => instructionCycles i == (if (x.toNat%128==51 || x.toNat%128==59) && x.toNat/2^25==1 then 4 else 1)""")
    for mode in ("keygen","sign","verify"):
        code=(HERE/"images"/(mode+".code")).read_bytes();assert not (HERE/"images"/(mode+".data")).read_bytes()
        words=struct.unpack(f"<{len(code)//4}I",code);pieces=[];imports=[];lens[mode]=len(words)
        for i in range(0,len(words),64):
            name=mode+"Slice"+str(i//64);mod=name[0].upper()+name[1:];pieces.append(name);imports.append(N+"."+mod)
            literals=[f"0x{w:08x}#32" for w in words[i:i+64]]
            rows=",\n".join("  "+", ".join(literals[j:j+8]) for j in range(0,len(literals),8))
            add(mod,[N+".Price"],f"def {name} : List (BitVec 32) := [\n{rows}\n]\ntheorem {name}_priced : {name}.all priced = true := by decide")
        raw=mode+"Raw"
        s=f"def {raw} := "+" ++ ".join(pieces)+f"\ndef {mode} : Image := ⟨{raw}, []⟩\n"
        s+=f"theorem {mode}_prices : {mode}.code.all priced = true := by simp only [{mode},{raw},List.all_append,Bool.true_and,"+",".join(x+"_priced" for x in pieces)+"]\n"
        s+=f"theorem {mode}_length : {raw}.length = {len(words)} := by decide\n"
        s+=f"theorem {mode}_bytes : {mode}.byteSize = {len(code)} := by change 4*{raw}.length+0=_; rw [{mode}_length]\n"
        add(mode.title(),imports,s)
    add("Images",[N+"."+x for x in ("Keygen","Sign","Verify")],"")
    return mods,lens
def binding(n,write,read,gate):
    def pc(i):return str(4096+4*i)+"#64"
    def word(i,ins):
        return f"private theorem at{n}{i} (t : MachineState) (h : t.pc={pc(i)}) : fetch {n} t=some (.base ({ins})) := by unfold fetch; rw [h]; rfl\n"
    code="import "+N+"."+n.title()+"\nimport "+N+".TopOps\nnamespace "+N+"\nopen RiscvZkvm.Rv64 ShrincsGolf.Riscv\nset_option maxRecDepth 8192\n"
    for i,ins in ((write,".ADDI .x6 .x0 577#12"),(write+1,".SD .x5 .x6 0xd98#12"),(read,".LD .x13 .x5 24#12"),(gate,".BNE .x29 .x13 12#13"),(gate+1,".ADDI .x10 .x0 1#12"),(gate+2,".JALR .x0 .x1 0#12"),(gate+3,".ADDI .x10 .x0 0#12"),(gate+4,".JALR .x0 .x1 0#12")):code+=word(i,ins)
    code+=f"""theorem {n}_write_top (s : MachineState) (p : s.pc={pc(write)}) (base : s.getReg .x5=0x3000#64) :
    Steps {n} s 2 2 (wroteTop s ((s.pc+4)+4)) := by
  apply store_core s base (at{n}{write} s p)
  intro t h; exact at{n}{write+1} t (by rw [h,p]; rfl)
theorem {n}_read_top (s : MachineState) (p : s.pc={pc(read)}) (row : s.getReg .x5=0x2d80#64)
    (val : s.getMem tableAddress=577#64) :
    Steps {n} s 1 1 ((s.setReg .x13 577#64).setPC (s.pc+4)) :=
  read_core s row val (at{n}{read} s p)
theorem {n}_return_verdict (s : MachineState) (p : s.pc={pc(gate)}) (expected : s.getReg .x13=577#64) :
    Steps {n} s 3 3 (returned s (if s.getReg .x29=577#64 then 1 else 0)) := by
  rw [←expected]
  apply gate_core s (at{n}{gate} s p)
"""
    for j in range(1,5):code+=f"  · intro t h; exact at{n}{gate+j} t (by rw [h,p]; rfl)\n"
    return code+"end "+N+"\n"
def compile_one(lean,d,name,body,checks):
    file=d/(name.replace(".","/")+".lean");file.parent.mkdir(parents=True,exist_ok=True)
    file.write_text(body+"\nset_option format.width 800\n"+"".join("#print axioms "+N+"."+k+"\n" for k in checks))
    cmd=[lean,"-j1","-M540","-R",str(d),"-o",str(file.with_suffix(".olean")),str(file)]
    run=subprocess.run(cmd,env=dict(os.environ,LEAN_PATH=str(d)),capture_output=True,text=True,timeout=38)
    if run.returncode or run.stderr or ("warning:" in run.stdout and not name.startswith("RiscvZkvm.")):
        raise RuntimeError(name+"\n"+(run.stdout+run.stderr).replace(str(d)+"/","")[:2300])
    facts={}
    for k in checks:
        pat=re.escape("'"+N+"."+k+"'")+r" (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
        hs=re.findall(pat,run.stdout);assert len(hs)==1
        facts[k]=[s.strip() for s in hs[0].split(",") if s];assert set(facts[k])<={"propext","Classical.choice","Quot.sound"}
    return facts
def check(lean,dev=None):
    u,steps,pins=trusted();u[N+".Steps"]=steps
    ops=(HERE/"TopOps.lean").read_text();u[N+".TopOps"]=ops
    im,lens=images();u.update(im)
    bnd={N+".SignTop":binding("sign",295,508,529),N+".VerifyTop":binding("verify",371,584,605)};u.update(bnd)
    sub=(HERE/"Submission.lean").read_text();u[N+".Submission"]=sub
    version=subprocess.check_output([lean,"--version"],text=True).strip();assert "819816b2" in version and "4.33.1" in version
    facts={};hashes={name:sha(body.encode()) for name,body in u.items()}
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as td:
        d=dev or Path(td);d.mkdir(parents=True,exist_ok=True)
        for name,body in u.items():
            checks=re.findall(r"^theorem (\w+)",body,re.M) if name.startswith(N+".") else []
            # Optional diagnostic cache is content keyed on the compiler, this module and every local import.
            # Receipts always use the default fresh temporary build.
            key=sha((version+body+str(checks)+"".join(hashes[x] for x in re.findall(r"^import (\S+)",body,re.M) if x in hashes)).encode())
            cache=d/(name+".dev.json")
            if dev and cache.exists() and (d/(name.replace(".","/")+".olean")).exists():
                old=json.loads(cache.read_text())
                if old["key"]==key:facts.update(old["facts"]);continue
            got=compile_one(lean,d,name,body,checks);facts.update(got)
            if dev:cache.write_text(json.dumps(dict(key=key,facts=got)))
        packet=Path(td)/"candidate";packet.mkdir()
        files={**im,N+".Steps":steps,N+".TopOps":ops,**bnd,N+".Submission":sub,N+".Wire":(HERE/"Wire.lean").read_text(),
            "Solution":"".join("import "+N+"."+i+"\n" for i in ("Submission","Wire","SignTop","VerifyTop"))+"namespace ShrincsGolf.Challenge\ndef submission : ShrincsGolf.Submission := "+N+".submission\nend ShrincsGolf.Challenge\n"}
        for name,src in files.items():
            f=packet/(name.replace(".","/")+".lean");f.parent.mkdir(parents=True,exist_ok=True);f.write_text(src)
        claim=dict(S=2981,A=9860,C=596200,layout=dict(message=48,secret_key=0,public_key=32,signature=80))
        (packet/"claim.json").write_text(json.dumps(claim))
        with tarfile.open(ARCHIVE) as t:
            for path in ("verifier/check_submission.py","verifier/promotion.py"):
                f=Path(td)/path;f.parent.mkdir(exist_ok=True);f.write_bytes(get(t,path))
        policy=json.loads(subprocess.check_output([sys.executable,"-B",str(Path(td)/"verifier/check_submission.py"),str(packet)],text=True))
        assert policy["ok"] and policy["claim"]==claim and not policy["errors"]
    return dict(source_revision=REV,source_sha256=PIN,riscv_sha256=RVD,official_checker=False,certificate_exported=False,
        command="python3 -B bgs37/compact190/machine.py --receipt bgs37/compact190/machine.json",compiler=version,
        image_sha256={k:sha((HERE/"images"/(k+".code")).read_bytes()) for k in lens},image_words=lens,
        source_policy=policy,source_policy_exit=0,module_sha256=hashes,upstream_declarations_sha256=pins,theorems=facts,
        scope="Admission, byte sizes, all instruction decode/prices, and the actual top-row initialization, parameter read and accumulator verdict in both images (2, 1, 3 ordinary steps/cycles). Each segment states its entry PC/register/memory preconditions. Intervening decoder loops, all-input runtime, and the full security/completeness certificate remain open.")
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--lean",type=Path,default=ROOT/".cache/lean-mini/bin/lean")
    p.add_argument("--receipt",type=Path);p.add_argument("--diagnostic-cache",action="store_true")
    a=p.parse_args()
    if a.diagnostic_cache and a.receipt:p.error("a receipt requires a clean native build")
    r=check(str(a.lean.resolve()),ROOT/".cache/c14-machine-diagnostic" if a.diagnostic_cache else None)
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+"\n")
    print(json.dumps(dict(words=sum(r["image_words"].values()),theorems=len(r["theorems"]),source_policy=r["source_policy"]["ok"],official_checker=False)))
