"""Native Lean replay on the ordinary binary-search loop in the frozen Gate16 verifier."""
import argparse
import json
import re
import struct
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path.insert(0,str(HERE.parent/"full"))
import probepaths
import carryproof as previous
from wireproof import compile_unit, sha
pinned=previous.pinned
N="ShrincsGolfCandidate.Enum15.Full.Gate16"
BASE="334eef7a430eefcc8ee875b48a5c6cdd01e98e90"
WORD_PIN="15e038a1d4768ff51e32fdde9dc196e038b0caeeedd3f78544878462716cf230"
DATA_PIN="e92b5ac6e05dc71481f22b281c8665c0c1292e186fdc9186ddc190a88015d5f0"
# PC-relative immediates are encoded in the declared bit width.
OPS={
 0x283c:"base (.ADDIW .x20 .x20 0#12)",0x2840:"base (.ADDI .x25 .x26 0#12)",
 0x2844:"base (.BGE .x20 .x26 0x1ec8#13)",0x2848:"base (.SUB .x14 .x25 .x20)",
 0x284c:"base (.SRLIW .x27 .x14 1#5)",0x2850:"word .add .x26 .x27 .x20",
 0x2854:"base (.SLLI .x1 .x26 4#6)",0x2858:"base (.ADD .x1 .x19 .x1)",
 0x285c:"base (.LD .x14 .x1 8#12)",0x2860:"base (.BEQ .x14 .x24 32#13)",
 0x2864:"base (.SLTU .x1 .x24 .x14)",0x2868:"base (.BNE .x1 .x0 12#13)",
 0x286c:"base (.ADD .x20 .x27 .x20)",0x2870:"base (.ADDI .x20 .x20 1#12)",
 0x2874:"base (.BNE .x1 .x0 0x1fc8#13)",0x2878:"base (.ADDI .x26 .x25 0#12)",
 0x287c:"base (.JAL .x0 0x1fffc0#21)",0x2880:"base (.LD .x14 .x1 0#12)",
 0x2884:"base (.SLTU .x1 .x23 .x14)",0x2888:"base (.BEQ .x1 .x0 0x1fe4#13)",
 0x288c:"base (.JAL .x0 0x1fffe8#21)"}
def module(imports,body):
    return "".join("import "+i+"\n" for i in imports)+"namespace "+N+"\nopen RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv\nset_option maxRecDepth 8192\n"+body+"\nend "+N+"\n"
def word_modules(code):
    words=struct.unpack("<%dI"%(len(code)//4),code)
    first=min(OPS);last=max(OPS);left=(first-4096)//4;right=(last-4096)//4+1
    def literal(name,chunk):
        return "def "+name+" : List (BitVec 32) := ["+",".join(f"0x{v:08x}#32" for v in chunk)+"]\n"+f"theorem {name}_len : {name}.length={len(chunk)} := rfl\n"
    chunks={};defs="""theorem joinedWords {a b : List (BitVec 32)} {m n : Nat} (ha : a.length=m) (hb : b.length=n) :
    (a++b).length=m+n := by rw [List.length_append,ha,hb]
""";imports=[]
    def region(name,ws):
        nonlocal defs
        parts=[]
        for start in range(0,len(ws),240):
            mod=N+"."+name.title()+str(start);imports.append(mod);buf=""
            for j in range(start,min(start+240,len(ws)),60):
                k=name+str(j);parts.append(k);buf+=literal(k,ws[j:min(j+60,len(ws))])
            chunks[mod]=module(["ShrincsGolf.Riscv"],buf)
        def tree(xs,proof):
            if len(xs)==1:return xs[0]+("_len" if proof else "")
            m=len(xs)//2;a=tree(xs[:m],proof);b=tree(xs[m:],proof)
            return f"(joinedWords {a} {b})" if proof else f"({a} ++ {b})"
        defs+=f"def {name} := {tree(parts,False)}\ntheorem {name}_len : {name}.length={len(ws)} := {tree(parts,True)}\n"
    region("front",words[:left]);region("suffixWords",words[right:])
    defs+=literal("probeWords",words[left:right])
    defs+="def verifyImage (d : List Byte) : Image := ⟨front ++ (probeWords ++ suffixWords), d⟩\n"
    cert=""
    for pc,op in OPS.items():
        i=(pc-4096)//4
        cert+=f"""theorem fetch{pc:x} (d : List Byte) (s : MachineState) (hp : s.pc=0x{pc:x}#64) :
    fetch (verifyImage d) s = some (.{op}) := by
  have n : front.length ≤ {i} := by rw [front_len]; decide
  have cell : (verifyImage d).code[{i}]? = some 0x{words[i]:08x}#32 := by
    change (front ++ (probeWords ++ suffixWords))[{i}]? = _
    rw [List.getElem?_append_right n, front_len]
    rfl
  unfold fetch
  rw [hp]
  change (match (verifyImage d).code[{i}]? with | some w => decodeInstruction w | none => none)=_
  rw [cell]; rfl
"""
    return {**chunks,N+".Words":module(imports,defs),N+".Fetch":module([N+".Words"],cert),
            N+".Paths":module([N+".Fetch",N+".Steps","Init.Omega"], "set_option linter.unusedVariables false\nset_option linter.unusedSimpArgs false\n"+probepaths.generate(OPS))}
def run(dev=False):
    lean=ROOT/".cache/lean-mini/bin/lean";ver=subprocess.check_output([lean,"--version"],text=True).strip();assert "819816b2" in ver
    code=(HERE/"images/verify.code").read_bytes();data=(HERE/"images/verify.data").read_bytes()
    assert sha(code)==WORD_PIN and sha(data)==DATA_PIN
    lock=json.loads((ROOT/"sources/PROMOTION-2890-356.json").read_bytes());arc=ROOT/"sources"/lock["archive"];assert sha(arc.read_bytes())==lock["archive_sha256"]
    base,steps,pins=pinned.trusted()
    with tarfile.open(arc) as a,tarfile.open(pinned.ARCHIVE) as b:
        contract={}
        for path in ("ShrincsGolf/Riscv.lean","ShrincsGolf/Parameters.lean","ShrincsGolf/Programs.lean","ShrincsGolf/Statements.lean","lake-manifest.json"):
            v=pinned.get(a,path);assert v==pinned.get(b,path);contract[path]=sha(v)
        assert sha(pinned.decl(pinned.get(a,"Bgs4/Machine/Rv.lean").decode(),"Steps").encode())==pins["Bgs4/Machine/Rv:Steps"]
    table_path=HERE/"language-kernel.json";table=json.loads(table_path.read_bytes())
    search=(HERE.parent/"Search.lean").read_text()
    assert table["signed_image_revision"]==BASE and table["source_sha256"]["Search"]==sha(search.encode())
    assert table["images"]["verify"]["code_sha256"]==WORD_PIN and table["images"]["verify"]["data_sha256"]==DATA_PIN
    units={N+".Steps":steps.replace(pinned.N,N),"Search":search,**word_modules(code)}
    files=("ProbeMachine.lean","ProbeIndex.lean","ProbeEdges.lean","ProbeIteration.lean","ProbeLoop.lean")
    for f in files:units[N+"."+f.removesuffix(".lean")]=(HERE/f).read_text()
    def build(d,diag):
        hashes={};proofs={};fallback=str(d)+":"+str(ROOT/".cache/ss-digits-work") if diag else str(d)
        for name,body in (({} if diag else base)|units).items():
            stamp=d/(name+".dev.json");obj=d/(name.replace(".","/")+".olean")
            deps=[hashes[k] for k in re.findall(r"^import ([.\w]+)",body,re.M) if k in hashes]
            key=sha(json.dumps([ver,body,deps,sha((HERE.parent/"full/wireproof.py").read_bytes())]).encode())
            if diag and stamp.is_file() and obj.is_file() and (cache:=json.loads(stamp.read_text()))["key"]==key:
                dig,ax=cache["hash"],cache["axioms"]
            else:
                dig,ax=compile_unit(lean,d,name,body,ns=N,libpath=fallback)
                if diag:stamp.write_text(json.dumps(dict(key=key,hash=dig,axioms=ax)))
            hashes[name]=dig
            if name.startswith(N+"."):proofs.update({N+"."+k:v for k,v in ax.items()})
        return hashes,proofs
    if dev:
        tmp=ROOT/".cache/gate16-probe-dev";tmp.mkdir(exist_ok=True);h,proof=build(tmp,True)
    else:
        with tempfile.TemporaryDirectory(dir=ROOT/".cache") as tmp:h,proof=build(Path(tmp),False)
    return dict(command="python3 -B enum15/gate16/probeproof.py",native_arguments=["-j1","-M540","38s per module"],compiler=ver,
                signed_image_revision=BASE,parent_revision=lock["promoted"],parent_archive_sha256=lock["archive_sha256"],official_sources_sha256=contract,
                rv_source_archive_sha256=pinned.RVD,pinned_declarations_sha256=pins,code_sha256=sha(code),data_sha256=sha(data),
                fetch_words={hex(p):f"{struct.unpack_from('<I',code,p-4096)[0]:08x}" for p in OPS},
                source_sha256={f:sha((HERE/f).read_bytes()) for f in (*files,"probeproof.py","probepaths.py")},compiler_driver_sha256=sha((HERE.parent/"full/wireproof.py").read_bytes()),
                math_receipt_sha256=sha(table_path.read_bytes()),search_source_sha256=sha(search.encode()),
                generated_modules_sha256=h,checked_declarations=proof,
                scope="For any runtime row satisfying the two aligned load contracts, monotone prefixes, a live upper endpoint, cap at most 524 and interval width below 64: the exact frozen verifier returns the first strictly larger prefix at PC 0x270c, preserving memory, in at most 108 ordinary cycles (no hashes). At equal entry bounds AtBounds requires the exit PC already. Does not establish outer-loop callers, row initialization or whole-program costs.",
                official_checker=False,official_score=None)
if __name__=="__main__":
    p=argparse.ArgumentParser();g=p.add_mutually_exclusive_group();g.add_argument("--development",action="store_true");g.add_argument("--record",action="store_true");opts=p.parse_args()
    result=run(opts.development);dest=HERE/"probe-kernel.json"
    if opts.record:dest.write_text(json.dumps(result,indent=2)+"\n")
    elif not opts.development:assert json.loads(dest.read_bytes())==result
    print(len(result["checked_declarations"]),"declarations checked on the frozen Gate16 verifier")
