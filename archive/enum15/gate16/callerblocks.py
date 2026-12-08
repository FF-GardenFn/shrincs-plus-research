"""Generate straight-line execution proofs and fetch lemmas from the complete Gate16 verify image.

Each path has explicit branch and memory guards. Lean checks every word with the organizer's
decoder and every transition with ordinaryStep; this generator is not an instruction oracle.
"""
import struct
from probeproof import N,module

def seq(lo,hi):
    return list(range(lo,hi,4))

# Each pair is (executed PCs, destination). Branches can land outside the listed interval.
PATHS={
    "chooseRow":(seq(0x275c,0x2788),0x2788),
    "zeroLeft":([0x2788,0x27a0,0x27a4],0x27a8),
    "loadLeft":([0x2788,*seq(0x278c,0x27a0)],0x27a8),
    "mass":(seq(0x27a8,0x27c8),0x27c8),
    "rankBelowHi":([0x27c8,0x27cc,0x27d0],0x2818),
    "rankAboveHi":([0x27c8,0x27cc,0x27d0],0x27d4),
    "rankBelowLo":([0x27c8,0x2810,0x2814],0x2818),
    "rankAtLeastLo":([0x27c8,0x2810,0x2814],0x27d4),
    "noProbe":([0x2818],0x270c),
    "setTarget":(seq(0x2818,0x283c),0x2848),
    "residual":(seq(0x270c,0x2740),0x2740),
}
def sx(x,n):
    return x-(1<<n) if x&(1<<(n-1)) else x

def decode(w,pc,read):
    op=w&127;rd=w>>7&31;f=w>>12&7;rs1=w>>15&31;rs2=w>>20&31;f7=w>>25
    a,b=read(rs1),read(rs2);r=f".x{rd}";x=f".x{rs1}";y=f".x{rs2}"
    imm=w>>20;i=f"{imm}#12";ext=f"signExtend12 {i}"
    # (encoded Lean Instr, rd, new value, optional load address, optional guard and target)
    if op==0x33:
        name,term={
          (0,0):("ADD",f"{a}+{b}"),(32,0):("SUB",f"{a}-{b}"),
          (0,2):("SLT",f"if BitVec.slt {a} {b} then 1#64 else 0#64"),
          (0,3):("SLTU",f"flagLT {a} {b}"),(0,7):("AND",f"{a} &&& {b}")}[f7,f]
        return f"base (.{name} {r} {x} {y})",rd,term,None,None
    if op==0x3b:
        assert (f7,f)==(32,0)
        return f"word .sub {r} {x} {y}",rd,f"(({a}.truncate 32)-({b}.truncate 32)).signExtend 64",None,None
    if op==0x1b:
        assert f==0
        return f"base (.ADDIW {r} {x} {i})",rd,f"(({a}.truncate 32)+(({ext}).truncate 32)).signExtend 64",None,None
    if op==0x13:
        if f==1:return f"base (.SLLI {r} {x} {imm%64}#6)",rd,f"{a} <<< ({imm%64}:Nat)",None,None
        name,term={0:("ADDI",f"{a}+({ext})"),3:("SLTIU",f"flagLT {a} ({ext})"),
                   4:("XORI",f"{a} ^^^ ({ext})")}[f]
        return f"base (.{name} {r} {x} {i})",rd,term,None,None
    if op==3:
        assert f==3
        addr=f"({a}+({ext}))"
        return f"base (.LD {r} {x} {i})",rd,f"s.getMem {addr}",addr,None
    if op==99:
        off=(w>>31<<12)|((w>>7&1)<<11)|((w>>25&63)<<5)|((w>>8&15)<<1)
        name,guard={0:("BEQ",f"{a} == {b}"),1:("BNE",f"{a} != {b}"),
                    5:("BGE",f"BitVec.slt {a} {b}")}[f]
        return f"base (.{name} {x} {y} {off}#13)",None,None,None,(name,guard,pc+sx(off,13))
    if op==0x6f:
        assert rd==0
        off=(w>>31<<20)|((w>>12&255)<<12)|((w>>20&1)<<11)|((w>>21&1023)<<1)
        return f"base (.JAL .x0 {off}#21)",None,None,None,("JAL","",pc+sx(off,21))
    raise ValueError((hex(pc),hex(w)))

def certify_block(name,path,out,words):
    code=[];regs={};entry="s";guards=[];hyp=[];calls=[];ins={}
    def rd(r):return regs.get(r,"0#64" if r==0 else f"(s.getReg .x{r})")
    for j,pc in enumerate(path):
        dest=path[j+1] if j+1<len(path) else out
        tag=f"{name}{pc:x}";op,r,val,addr,cond=decode(words[pc],pc,rd);ins[pc]=op
        startpc="hp" if j==0 else f"p{j}"
        src="s" if j==0 else f"({entry} s)"
        modify=src;extra=""
        if addr:
            code.append(f"def {tag}Addr (s : MachineState) : Word := {addr}")
            guards.append(f"(g{j} : accessValid ({tag}Addr s) 8=true)")
            base=words[pc]>>15&31;off=words[pc]>>20
            hyp.append(f"  have v{j} : accessValid ({src}.getReg .x{base} + signExtend12 {off}#12) 8=true := g{j}")
            extra+=f",v{j}"
        if r is not None:
            code.append(f"def {tag}V (s : MachineState) : Word := {val}")
            modify=f"({src}.setReg .x{r} ({tag}V s))";regs[r]=f"({tag}V s)"
        if cond:
            kind,expr,target=cond;take=dest==target
            assert take or (kind!="JAL" and dest==pc+4)
            if kind!="JAL":
                x=words[pc]>>15&31;y=words[pc]>>20&31
                vb=str(not take if kind=="BGE" else take).lower()
                code.append(f"def {tag}Guard (s : MachineState) : Bool := {expr}")
                guards.append(f"(g{j} : {tag}Guard s={vb})")
                if kind=="BGE":
                    condsem=f"BitVec.slt ({src}.getReg .x{x}) ({src}.getReg .x{y})"
                    hyp.append(f"  have b{j} : ({condsem})={str(not take).lower()} := g{j}")
                else:
                    sym="==" if kind=="BEQ" else "!="
                    hyp.append(f"  have b{j} : ({src}.getReg .x{x} {sym} {src}.getReg .x{y})={vb} := g{j}")
                extra+=f",b{j}"
        step=f"{tag}S";code.append(f"def {step} (s : MachineState) : MachineState := {modify}.setPC 0x{dest:x}#64")
        hyp.append(f"  have h{j} : ordinaryStep {src} (.{op})=some ({step} s) := by\n    simp only [ordinaryStep,wordResult,memoryArgumentsValid,memAccess,execInstrBr{extra},{startpc},if_true,Bool.false_eq_true,if_false,not_true_eq_false,not_false_eq_true] <;> rfl")
        calls.append(f"Steps.step (callerFetch{pc:x} d {src} {startpc}) h{j}")
        if j+1<len(path):hyp.append(f"  have p{j+1} : ({step} s).pc=0x{dest:x}#64 := rfl")
        entry=step
    code.append(f"abbrev {name}End := {entry}")
    code.append(f"theorem {name}_steps (d : List Byte) (s : MachineState) (hp : s.pc=0x{path[0]:x}#64) "+
                " ".join(guards)+f" :\n    Steps (verifyImage d) s {len(path)} {len(path)} ({name}End s) := by")
    code.extend(hyp);code.append("  exact "+" (".join(calls)+" (Steps.refl _)" + ")"*(len(calls)-1))
    code.append(f"theorem {name}_reg (s : MachineState) (r : Reg) : ({name}End s).getReg r =\n  (match r with")
    for r,v in sorted(regs.items()):code.append(f"   | .x{r} => {v}")
    code.append("   | _ => s.getReg r) := by cases r <;> rfl")
    code.append(f"theorem {name}_mem (s : MachineState) : ({name}End s).mem=s.mem := rfl")
    code.append(f"theorem {name}_pc (s : MachineState) : ({name}End s).pc=0x{out:x}#64 := rfl")
    return "\n".join(code)+"\n",ins

def fetch_modules(words,ops):
    # Reuse the exact 'front' balanced list in the previously checked image. Derive every
    # lookup compositionally from small concrete leaves instead of expanding 1,500 words.
    left=(0x283c-4096)//4
    leaves=[(f"front{i}",min(60,left-i)) for i in range(0,left,60)]
    def build(xs):
        if len(xs)==1:return (xs[0][0],xs[0][1],xs[0][0]+"_len",None,None)
        m=len(xs)//2;a,b=build(xs[:m]),build(xs[m:])
        return f"({a[0]} ++ {b[0]})",a[1]+b[1],f"(joinedWords {a[2]} {b[2]})",a,b
    tree=build(leaves)
    def cell(t,i):
        name,n,length,a,b=t
        if not a:return "(by rfl)"
        if i<a[1]:return f"(wordLeft {a[0]} {b[0]} {a[1]} {i} {a[2]} (by decide) {cell(a,i)})"
        j=i-a[1];return f"(wordRight {a[0]} {b[0]} {a[1]} {j} {a[2]} {cell(b,j)})"
    common="""theorem wordLeft (a b : List (BitVec 32)) (n i : Nat) {w : BitVec 32} (len : a.length=n)
    (lt : i<n) (atI : a[i]?=some w) : (a++b)[i]?=some w :=
  (List.getElem?_append_left (show i<a.length by omega)).trans atI
theorem wordRight (a b : List (BitVec 32)) (n j : Nat) {w : BitVec 32} (len : a.length=n)
    (atI : b[j]?=some w) : (a++b)[n+j]?=some w := by
  rw [List.getElem?_append_right (show a.length≤n+j by omega),len,Nat.add_sub_cancel_left]
  exact atI
"""
    r={N+".WordLookup":module([N+".Words","Init.Omega"],common)}
    items=sorted(ops)
    for start in range(0,len(items),8):
        src=""
        for pc in items[start:start+8]:
            i=(pc-4096)//4;assert 0<=i<left
            src+=f"""theorem callerFetch{pc:x} (d : List Byte) (s : MachineState) (hp : s.pc=0x{pc:x}#64) :
    fetch (verifyImage d) s = some (.{ops[pc]}) := by
  have picked : front[{i}]?=some 0x{words[pc]:08x}#32 := {cell(tree,i)}
  have w : (verifyImage d).code[{i}]?=some 0x{words[pc]:08x}#32 :=
    wordLeft front _ {left} {i} front_len (by decide) picked
  unfold fetch;rw [hp]
  change (match (verifyImage d).code[{i}]? with | some z => decodeInstruction z | none => none)=_
  rw [w];rfl
"""
        r[N+".CallerFetch"+str(start)]=module([N+".WordLookup"],src)
    return r

def units(code):
    words={4096+4*i:w for i,(w,) in enumerate(struct.iter_unpack("<I",code))};blocks={};ops={}
    for name,(pc,end) in PATHS.items():
        src,ins=certify_block(name,pc,end,words);blocks[name]=src
        for k,v in ins.items():assert ops.setdefault(k,v)==v
    result=fetch_modules(words,ops);imports=[k for k in result if ".CallerFetch" in k]
    for k,v in blocks.items():
        result[N+".Path"+k]=module([*imports,N+".LimbMath"],"set_option linter.unusedSimpArgs false\nset_option linter.unusedVariables false\n"+v)
    return result,ops
