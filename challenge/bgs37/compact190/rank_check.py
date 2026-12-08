"""Rebuild the actual C14 verification image and prove its rank gate under the official ordinary-step semantics."""
import argparse,json,re,subprocess,tempfile
from pathlib import Path
from machine import HERE,ROOT,REV,PIN,N,RVD,sha,trusted,images,compile_one
BASE="5470c762372364f3b73fba6610f3fe28480e91d0"
def pc(i):return f"{4096+4*i}#64"
def lines():
    seq=[(0,".JAL .x0 3304#21"),
         (826,".LUI .x31 1#20"),(827,".LBU .x19 .x31 0xbf2#12"),(828,".LBU .x6 .x31 0xbf3#12"),
         (829,".SLLI .x6 .x6 8#6"),(830,".OR .x19 .x19 .x6"),(831,".LBU .x6 .x31 0xbf4#12"),
         (832,".SLLI .x6 .x6 16#6"),(833,".OR .x19 .x19 .x6"),(834,".SRLI .x19 .x19 7#6"),
         (835,".LUI .x29 29#20"),(836,".ADDI .x29 .x29 1744#12"),(837,".BGEU .x19 .x29 508#13"),
         (964,".ADDI .x5 .x0 1#12"),(965,".ADDI .x10 .x0 1#12"),(966,".ECALL")]
    return seq
def header(imports):
    return "".join(f"import {N}.{k}\n" for k in imports)+"namespace "+N+".RankGate\nopen RiscvZkvm.Rv64 ShrincsGolf.Riscv\nset_option maxRecDepth 8192\nset_option maxHeartbeats 400000\n"
def words():
    s=header(["Verify"])
    for i,ins in lines():
        s+=f"theorem at{i} (s : MachineState) (p : s.pc={pc(i)}) : fetch verify s=some (.base ({ins})) := by unfold fetch; rw [p]; rfl\n"
    return s+"end "+N+".RankGate\n"
def prefix():
    s=header(["Steps","RankBytes","RankWords"])
    s+="""
private theorem loadByteAt (s : MachineState) (dest : Reg) (imm : BitVec 12) (addr : Word)
    (base : s.getReg .x31+signExtend12 imm=addr) (v : accessValid addr 1=true) :
    ordinaryStep s (.base (.LBU dest .x31 imm)) =
      some ((s.setReg dest ((s.getByte addr).zeroExtend 64)).setPC (s.pc+4)) := by
  simp only [ordinaryStep,memoryArgumentsValid,memAccess,base,v,if_true,execInstrBr]
def part (s : MachineState) (a : Word) := (s.getByte a).zeroExtend 64
def regRank (s : MachineState) := loadedBits (s.getByte 3058#64) (s.getByte 3059#64) (s.getByte 3060#64)
"""
    a,b,c="(part s 3058#64)","(part s 3059#64)","(part s 3060#64)"
    pair=f"({a} ||| ({b} <<< 8))";all3=f"({pair} ||| ({c} <<< 16))"
    outs=[None,(31,"4096#64"),(19,a),(6,b),(6,b+" <<< 8"),(19,pair),(6,c),(6,c+" <<< 16"),(19,all3),(19,"regRank s"),(29,"118784#64"),(29,"120528#64")]
    seq=lines()
    for j,opnd in enumerate(outs):
        before="s" if j==0 else f"(t{j} s)"
        body=before if opnd is None else before+f".setReg .x{opnd[0]} ({opnd[1]})"
        s+=f"def t{j+1} (s : MachineState) := ({body}).setPC {pc(seq[j+1][0])}\n"
        extra=f" (hp : s.pc={pc(0)})" if j==0 else ""
        proof="by change some (s.setPC (s.pc+3304#64))=_; rw [hp]; rfl" if j==0 else "rfl"
        if j in (2,3,6):
            reg,addr,immediate={2:(19,3058,"0xbf2"),3:(6,3059,"0xbf3"),6:(6,3060,"0xbf4")}[j]
            proof=f"by\n  apply (loadByteAt {before} .x{reg} {immediate}#12 {addr}#64 (by change 4096#64+signExtend12 {immediate}#12={addr}#64; decide) (by decide)).trans\n  rfl"
        s+=f"private theorem ord{j} (s : MachineState){extra} : ordinaryStep {before} (.base ({seq[j][1]}))=some (t{j+1} s) := {proof}\n"
    s+="theorem read_prefix (s : MachineState) (p : s.pc=4096#64) : Steps verify s 12 12 (t12 s) := by\n"
    for j in range(12):
        state="s p" if j==0 else f"(t{j} s) rfl"
        s+=f"  refine Steps.step (at{seq[j][0]} {state}) (ord{j} s"+(" p" if j==0 else "")+f") (k := {11-j}) (c := {11-j}) ?_\n"
    s+="  exact Steps.refl _\n"
    s+="theorem read_rank (s : MachineState) : (t12 s).getReg .x19=regRank s := rfl\n"
    s+="theorem read_bound (s : MachineState) : (t12 s).getReg .x29=120528#64 := rfl\n"
    s+="theorem read_memory (s : MachineState) (a : Word) : (t12 s).getMem a=s.getMem a := rfl\n"
    return s+"end "+N+".RankGate\n"
def check(lean,dev=False):
    assert sha((HERE/"images/verify.code").read_bytes())=="9a2f4d619602ff0578274898772013e414a27d2d32cfddf4b217651389351717"
    ver=subprocess.check_output([lean,"--version"],text=True).strip();assert "819816b2" in ver
    units,steps,pins=trusted();del units["ShrincsGolf.Statements"] # not imported by these theorems
    units[N+".Steps"]=steps
    ims,_=images();im={k:v for k,v in ims.items() if k.endswith(".Price") or ".Verify" in k}
    rec=json.loads((HERE/"machine.json").read_text())
    for m,src in im.items():assert sha(src.encode())==rec["module_sha256"][m]
    units.update(im);units[N+".Wire"]=(HERE/"Wire.lean").read_text()
    local={N+".RankBytes":(HERE/"RankBytes.lean").read_text(),N+".RankWords":words(),
        N+".RankPrefix":prefix(),N+".RankGate":(HERE/"RankGate.lean").read_text()}
    facts={};hashes={m:sha(x.encode()) for m,x in {**units,**local}.items()}
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as td:
        d=ROOT/".cache/c14-machine-diagnostic" if dev else Path(td)
        if not dev:
            for m,body in units.items():compile_one(lean,d,m,body,[])
        for m,body in local.items():
            names=re.findall(r"^theorem (\w+)",body,re.M)
            if m!=N+".RankBytes":names=["RankGate."+k for k in names]
            facts.update(compile_one(lean,d,m,body,names))
    return dict(source_revision=BASE,parent=REV,archive_sha256=PIN,riscv_sha256=RVD,compiler=ver,
        image_sha256=rec["image_sha256"]["verify"],official_checker=False,source_sha256=hashes,
        upstream_declarations_sha256=pins,theorems=facts,
        command="python3 -B bgs37/compact190/rank_check.py --receipt bgs37/compact190/rank-gate.json",
        scope="For every initial register/memory state at PC 4096, the three input bytes determine the 17-bit rank. "
        "All legal ranks reach word 838 in 13 ordinary steps/cycles with the wire rank in x19. All illegal ranks "
        "reach the actual reject ECALL in 15 ordinary steps/cycles with x5=x10=1. All memory words are unchanged. "
        "The official HALT costs one extra cycle. The remaining valid-rank expansion and cryptographic verifier are not proved here.")
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--lean",type=Path,default=ROOT/".cache/lean-mini/bin/lean")
    p.add_argument("--receipt",type=Path);p.add_argument("--diagnostic",action="store_true")
    a=p.parse_args()
    if a.receipt and a.diagnostic:p.error("a receipt requires a fresh native build")
    r=check(str(a.lean.resolve()),a.diagnostic)
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+"\n")
    print(json.dumps(dict(theorems=len(r["theorems"]),valid_prefix_cycles=13,invalid_to_halt=15,official_checker=False)))
