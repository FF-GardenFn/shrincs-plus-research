"""Generate four ordinary-step derivations for the high/low comparison (no new axioms)."""
FRAME="""def probeFrame (s t : MachineState) : Prop :=
  t.mem=s.mem ∧ t.getReg .x19=s.getReg .x19 ∧ t.getReg .x20=s.getReg .x20 ∧
  t.getReg .x23=s.getReg .x23 ∧ t.getReg .x24=s.getReg .x24 ∧ t.getReg .x25=s.getReg .x25 ∧
  t.getReg .x26=s.getReg .x26 ∧ t.getReg .x27=s.getReg .x27
"""
PARAMS="""(d : List Byte) (s : MachineState) (addr hi lo th tl : Word)
    (pc : s.pc=0x285c#64) (ha : s.getReg .x1=addr)
    (ht : s.getReg .x24=th) (hl : s.getReg .x23=tl)
    (vh : accessValid (addr+8) 8=true) (vl : accessValid addr 8=true)
    (mh : s.getMem (addr+8)=hi) (ml : s.getMem addr=lo)"""
CASES={
 "highAbove":("th.toNat < hi.toNat",True,[0x285c,0x2860,0x2864,0x2868,0x2874]),
 "highBelow":("hi.toNat < th.toNat",False,[0x285c,0x2860,0x2864,0x2868]),
 "tieAbove":("hi=th ∧ tl.toNat < lo.toNat",True,[0x285c,0x2860,0x2880,0x2884,0x2888,0x288c,0x2874]),
 "tieAtOrBelow":("hi=th ∧ lo.toNat ≤ tl.toNat",False,[0x285c,0x2860,0x2880,0x2884,0x2888])}
def generate(ops):
    lines=[FRAME]
    for name,(condition,above,path) in CASES.items():
        out=0x283c if above else 0x286c
        lines += [f"theorem {name} {PARAMS} (hc : {condition}) :",
                  f"    ∃ t, Steps (verifyImage d) s {len(path)} {len(path)} t ∧ t.pc=0x{out:x}#64 ∧",
                  f"      t.getReg .x1={int(above)}#64 ∧ probeFrame s t := by"]
        if name.startswith("high"):
            lines+=["  have ne : hi≠th := by intro e; rw [e] at hc; omega"]
        else:lines+=["  obtain ⟨eq,cmp⟩ := hc"]
        calls=[];state="s";hpc="pc"
        for idx,pc in enumerate(path):
            nextpc=path[idx+1] if idx+1<len(path) else out
            outstate=f"s{idx+1}";target=f"0x{nextpc:x}#64";op=ops[pc]
            load=pc in (0x285c,0x2880);less=pc in (0x2864,0x2884)
            term=f"{state}.setPC {target}"
            before=[]
            if load:
                high=pc==0x285c;imm=8 if high else 0
                address="addr+8" if high else "addr"
                val="hi" if high else "lo";vm="vh" if high else "vl";hm="mh" if high else "ml"
                before += [f"  have a{idx} : {state}.getReg .x1 + signExtend12 {imm}#12 = {address} := by",
                           "    change s.getReg .x1 + _ = _; rw [ha]"+("; exact BitVec.add_zero _" if not high else "; rfl"),
                           f"  have m{idx} : {state}.getMem ({address})={val} := {hm}"]
                term=f"({state}.setReg .x14 {val}).setPC {target}"
                extra=f",a{idx},{vm},m{idx}"
            elif less:
                high=pc==0x2864;reg=24 if high else 23
                val="hi" if high else "lo";th="th" if high else "tl";hr="ht" if high else "hl"
                before += [f"  have r{idx} : {state}.getReg .x{reg}={th} := {hr}",
                           f"  have v{idx} : {state}.getReg .x14={val} := rfl",
                           f"  have b{idx} : ({state}.getReg .x{reg}).ult ({state}.getReg .x14) = {str(above).lower()} := by",
                           f"    rw [r{idx},v{idx}]; simp only [BitVec.ult,decide_eq_true_eq,decide_eq_false_iff_not]; omega"]
                term=f"({state}.setReg .x1 {int(above)}#64).setPC {target}"
                extra=f",b{idx}"
            elif pc==0x2860:
                take=nextpc==0x2880
                before += [f"  have r{idx} : {state}.getReg .x14=hi := rfl",
                           f"  have v{idx} : {state}.getReg .x24=th := ht",
                           f"  have b{idx} : ({state}.getReg .x14 == {state}.getReg .x24) = {str(take).lower()} := by",
                           f"    rw [r{idx},v{idx}]; simp [{'eq' if take else 'ne'}]"]
                extra=f",b{idx}"
            elif pc in (0x2868,0x2874,0x2888):
                cond="==" if pc==0x2888 else "!="
                take=nextpc!=pc+4
                before += [f"  have b{idx} : ({state}.getReg .x1 {cond} {state}.getReg .x0) = {str(take).lower()} := rfl"]
                extra=f",b{idx}"
            else:
                assert pc==0x288c;extra=""
            lines+=before+[f"  let {outstate} := {term}",
                           f"  have h{idx} : ordinaryStep {state} (.{op})=some {outstate} := by",
                           f"    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr{extra},{hpc},if_true,Bool.false_eq_true,if_false] <;> rfl"]
            calls.append(f"Steps.step (fetch{pc:x} d {state} {hpc}) h{idx}")
            state=outstate;hpc=f"p{idx+1}"
            if idx+1<len(path):lines += [f"  have {hpc} : {state}.pc={target} := rfl"]
        lines += [f"  refine ⟨{state}, ?_, rfl, rfl, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩",
                  "  exact "+" (".join(calls)+" (Steps.refl _)" + ")"*(len(calls)-1)]
    return "\n".join(lines)+"\n"
