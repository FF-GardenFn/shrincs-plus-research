"""Generate ordinary-step proofs for the two final Merkle frame branches.

Each instruction and successor is checked by the signed image's fetch lemmas and
ordinaryStep. The tiny constant evaluator only proposes a next state to Lean.
"""
def unit(ns, title, imports, body):
    return ("".join("import "+ns+"."+i+"\n" for i in imports)
            +"namespace "+ns+"\nopen RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv\n"
            +"set_option maxRecDepth 8192\nset_option maxHeartbeats 600000\n"
            +"set_option linter.unusedSimpArgs false\n"+body+"\nend "+ns+"\n")

READY = """structure Ready (s : MachineState) (side : Word) : Prop where
  pc : s.pc=0x243c#64
  layer : s.getReg .x9=3#64
  height : s.getReg .x22=8#64
  last : s.getReg .x5=8#64
  physicalSide : s.getReg .x23=side
  tree : s.getReg .x18=0#64
  openedExt : s.getReg .x30=0#64
  siblingExt : s.getReg .x16=0#64

theorem final_args_valid (s : MachineState) (a : s.getReg .x10=0x1000#64)
    (b : s.getReg .x11=64#64) (c : s.getReg .x12=0x1200#64) : hashArgumentsValid s=true := by
  unfold hashArgumentsValid
  rw [a,b,c]; decide +kernel

def finalWords (right : Bool) (ol oh sl sh : Word) : List Word :=
  if right then [0x80003200#64,0,sl,sh,ol,oh,0,0] else [0x80003200#64,0,ol,oh,sl,sh,0,0]

structure HashFrame (s : MachineState) (right : Bool) (ol oh sl sh : Word) : Prop where
  pc : s.pc=0x24e0#64
  call : s.getReg .x5=0#64
  src : s.getReg .x10=0x1000#64
  len : s.getReg .x11=64#64
  dst : s.getReg .x12=0x1200#64
  valid : hashArgumentsValid s=true
  payload : s.readWords 0x1000#64 8=finalWords right ol oh sl sh
"""


def branch(ns, ops, right):
    pcs=([0x243c,0x2440,0x2444,0x2454,0x2458,0x245c]
         + (list(range(0x247c,0x2494,4)) if right else list(range(0x2460,0x247c,4)))
         + list(range(0x2494,0x24e0,4)))
    n=len(pcs); side=int(right);flag=str(right).lower()
    assert n==(31 if right else 32)
    body=(f"theorem frame_{'right' if right else 'left'} (d : List Byte) (s : MachineState) (ready : Ready s {side}#64) :\n"
          f"    ∃ t, Steps (verifyImage d) s {n} {n} t ∧ HashFrame t {flag} (s.getReg .x28) (s.getReg .x29) (s.getReg .x14) (s.getReg .x15) := by\n")
    known={0:0,9:3,22:8,5:8,23:side,18:0,30:0,16:0}
    original={9:"layer",22:"height",5:"last",23:"physicalSide",18:"tree",30:"openedExt",16:"siblingExt"}
    def val(reg):return known.get(reg,f"s.getReg .x{reg}")
    def word(v):return f"0x{v:x}#64" if isinstance(v,int) else "("+v+")"
    for i,pc in enumerate(pcs):
        t="s" if i==0 else f"t{i}";u=f"t{i+1}";nxt=pcs[i+1] if i+1<n else 0x24e0
        op=ops[hex(pc)];args=op.split();name=args[0][1:]
        regs=[int(x[2:]) for x in args[1:] if x.startswith(".x")]
        imm=int(args[-1].split("#")[0]) if "#" in args[-1] else None
        ref=[]
        def witness(r):
            nonlocal body
            key=f"q{i}_{r}"
            if key in ref:return
            rhs=word(val(r));pr="ready."+original[r] if r in original else "rfl"
            body+=f"  have {key} : {t}.getReg .x{r}={rhs} := {pr}\n"
            ref.append(key)
        outreg=None;addr=None
        if name in ("BNE","BEQ"):
            for r in regs:witness(r)
            equal=val(regs[0])==val(regs[1]); taken=equal if name=="BEQ" else not equal
            assert nxt==pc+(imm if taken else 4)
        elif name=="SD":
            a,r=regs;witness(a);witness(r);addr=val(a)+imm;v=val(r)
        elif name=="LUI":outreg=regs[0];v=imm<<12
        elif name=="JAL":
            assert regs==[0] and nxt==pc+imm
        else:
            outreg=regs[0]; rest=regs[1:]
            for r in rest:witness(r)
            vs=[val(r) for r in rest]
            assert all(isinstance(x,int) for x in vs)
            if name=="ANDI":v=vs[0]&imm
            elif name=="ADDI":v=vs[0]+imm
            elif name=="SLLI":v=vs[0]<<imm
            elif name=="SRLI":v=vs[0]>>imm
            elif name=="OR":v=vs[0]|vs[1]
            else:raise ValueError((pc,name))
        st=t
        if outreg is not None:
            known[outreg]=v;original.pop(outreg,None)
            st=f"({t}.setReg .x{outreg} {word(v)})"
        elif addr is not None:st=f"({t}.setMem {word(addr)} {word(v)})"
        body+=f"  let {u} := {st}.setPC 0x{nxt:x}#64\n"
        rules=["ordinaryStep","memoryArgumentsValid","memAccess","execInstrBr",*ref]
        if i==0:rules.append("ready.pc")
        body+=(f"  have v{i} : ordinaryStep {t} (.base ({op}))=some {u} := by\n"
               f"    simp only [{', '.join(rules)}] <;> rfl\n")
    # Build from the last step, one local theorem per instruction. Concrete remaining
    # lengths avoid re-elaborating a nested proof with dozens of implicit metavariables.
    prev=f"(Steps.refl t{n})"
    for i in reversed(range(n)):
        t=f"t{i}" if i else "s";pc=pcs[i]
        body+=(f"  have k{i} : Steps (verifyImage d) {t} {n-i} {n-i} t{n} :=\n"
               f"    Steps.step (word{pc:x} d {t} {'rfl' if i else 'ready.pc'}) v{i} {prev}\n")
        prev=f"k{i}"
    body+=f"  exact ⟨t{n}, k0, ⟨rfl,rfl,rfl,rfl,rfl,final_args_valid t{n} rfl rfl rfl,rfl⟩⟩\n"
    return unit(ns,"",["FrameBase"],body)


LINK = """def sideWord (b : Bool) : Word := if b then 1 else 0
def placementCost (b : Bool) : Nat := if b then 31 else 32

theorem place_frame (b : Bool) (d : List Byte) (s : MachineState) (ok : Ready s (sideWord b)) :
    ∃ t, Steps (verifyImage d) s (placementCost b) (placementCost b) t ∧
      HashFrame t b (s.getReg .x28) (s.getReg .x29) (s.getReg .x14) (s.getReg .x15) := by
  cases b
  · exact frame_left d s ok
  · exact frame_right d s ok

/-- No honest-key hypothesis. The chosen sibling low word is the OR of the
actual stored low word and the 15 bits of the computed child, even for malformed inputs. -/
theorem terminal_hash_frame (b : Bool) (d : List Byte) (s : MachineState)
    (pc : s.pc=0x2424#64) (start : s.getReg .x8=172#64) (h : s.getReg .x22=8#64)
    (l : s.getReg .x9=3#64) (height : s.getReg .x19=9#64) (tree : s.getReg .x18=0#64)
    (side : s.getReg .x23=sideWord b) (oe : s.getReg .x16=0#64) (se : s.getMem 0x4690#64=0#64) :
    ∃ v, Steps (verifyImage d) s (22+placementCost b) (22+placementCost b) v ∧
       fetch (verifyImage d) v=some (.base .ECALL) ∧
       HashFrame v b (s.getReg .x14) (s.getReg .x15)
         (restoreField (s.getMem 0x4680#64) (s.getReg .x14)) (s.getMem 0x4688#64) := by
  obtain ⟨t,st,rd⟩:=read_terminal d s pc start h
  obtain ⟨u,su,p⟩:=at_last d t rd.pc (rd.layer.trans l) (rd.height.trans h)
  obtain ⟨up,_,_,last,low,keep⟩:=p
  have k (r : Reg) (h1 : r≠.x1) (h5 : r≠.x5) (h14 : r≠.x14) :=
    keep r h1 h5 h14
  have ok : Ready u (sideWord b) :=
    ⟨up,(k .x9 (by decide) (by decide) (by decide)).trans (rd.layer.trans l),
      (k .x22 (by decide) (by decide) (by decide)).trans (rd.height.trans h),
      by rw [last,rd.total,height]; decide +kernel,
      (k .x23 (by decide) (by decide) (by decide)).trans (rd.side.trans side),
      (k .x18 (by decide) (by decide) (by decide)).trans (rd.tree.trans tree),
      (k .x30 (by decide) (by decide) (by decide)).trans (rd.openExt.trans oe),
      (k .x16 (by decide) (by decide) (by decide)).trans (rd.ext.trans se)⟩
  obtain ⟨v,sv,frame⟩ := place_frame b d u ok
  have hv:=frame.pc
  rw [k .x28 (by decide) (by decide) (by decide), rd.openLow,
      k .x29 (by decide) (by decide) (by decide), rd.openHigh,
      low, rd.low, rd.openLow, k .x15 (by decide) (by decide) (by decide), rd.high] at frame
  exact ⟨v,append_steps (append_steps st su) sv,word24e0 d v hv,frame⟩

theorem honest_terminal_hash (b : Bool) (d : List Byte) (s : MachineState) (sib : Word)
    (pc : s.pc=0x2424#64) (start : s.getReg .x8=172#64) (h : s.getReg .x22=8#64)
    (l : s.getReg .x9=3#64) (height : s.getReg .x19=9#64) (tree : s.getReg .x18=0#64)
    (side : s.getReg .x23=sideWord b) (oe : s.getReg .x16=0#64) (se : s.getMem 0x4690#64=0#64)
    (clear : s.getMem 0x4680#64=sib &&& ~~~matchMask)
    (matchH : s.getReg .x14 &&& matchMask=sib &&& matchMask) :
    ∃ v, Steps (verifyImage d) s (22+placementCost b) (22+placementCost b) v ∧
      fetch (verifyImage d) v=some (.base .ECALL) ∧
      HashFrame v b (s.getReg .x14) (s.getReg .x15) sib (s.getMem 0x4688#64) := by
  have hh:=terminal_hash_frame b d s pc start h l height tree side oe se
  rw [clear,recover_matched_word _ _ matchH] at hh
  exact hh
"""
