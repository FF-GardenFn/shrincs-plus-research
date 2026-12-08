"""Generate and check native Lean Steps certificates for the two actual raw-word adapters."""
from pathlib import Path
import argparse,json,struct,tarfile
from images import ROOT,LOCAL,ARCH
from source import get,decl,sha
from image_proof import build,NS
RVN='ShrincsGolfCandidate.Wct5.Machine.Rv'
def sx(v,n):return (v^(1<<(n-1)))-(1<<(n-1))
def program():
    out=['import '+NS+'.Sign','import '+NS+'.Verify','import '+RVN,'namespace '+NS,'open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv '+RVN,
         'set_option maxRecDepth 16384','set_option maxHeartbeats 5000000'];claims=[]
    out.append("""theorem fetch_literal {im : Image} {s : MachineState} {i : Instruction} {w : BitVec 32}
    {a : Word} {k : Nat} (hp : s.pc=a) (hg : 4096≤a.toNat ∧ a.toNat%4=0)
    (hk : (a.toNat-4096)/4=k) (hw : im.code[k]?=some w) (hd : decodeInstruction w=some i) :
    fetch im s=some i := by
  unfold fetch
  rw [hp,if_pos hg,hk,hw]
  exact hd""")
    claims.append('fetch_literal')
    out.append('''theorem lbu_effect (s : MachineState) (rd rs : Reg) (off : BitVec 12) (addr : Word)
    (ha : s.getReg rs + signExtend12 off = addr) (hv : accessValid addr 1 = true) :
    ordinaryStep s (.base (.LBU rd rs off)) = some ((s.setReg rd ((s.getByte addr).zeroExtend 64)).setPC (s.pc+4)) := by
  simp only [ordinaryStep,memoryArgumentsValid,memAccess,ha,hv,if_true,execInstrBr]
theorem sb_effect (s : MachineState) (rs rd : Reg) (off : BitVec 12) (addr : Word)
    (ha : s.getReg rs + signExtend12 off = addr) (hv : accessValid addr 1 = true) :
    ordinaryStep s (.base (.SB rs rd off)) = some ((s.setByte addr ((s.getReg rd).truncate 8)).setPC (s.pc+4)) := by
  simp only [ordinaryStep,memoryArgumentsValid,memAccess,ha,hv,if_true,execInstrBr]''')
    claims+=['lbu_effect','sb_effect']
    for name,tag,idx,tail,end in [('sign','sg',206,579,589),('verify','vr',0,473,487)]:
        data=(LOCAL/'images'/(name+'.code')).read_bytes();ws=struct.unpack('<%dI'%(len(data)//4),data);pcs=[idx,*range(tail,end)]
        out.append(f'def {tag}0 (s : MachineState) := s.setPC {4096+4*idx}#64')
        hs=[]
        for j,pc in enumerate(pcs):
            x=ws[pc];op=x&127;f=x>>12&7;rd=x>>7&31;a=x>>15&31;b=x>>20&31;imm=sx(x>>20,12);ii=x>>20
            nx=pc+1;name_i=tag+str(j);name_o=tag+str(j+1);s='('+name_i+' s)';r=lambda i:s+'.getReg .x'+str(i);new=s
            if op==0x6f:
                diff=sx((x>>31)<<20|(x&0xff000)|(x>>20&1)<<11|(x>>21&1023)<<1,21);assert rd==0 and diff%4==0;nx=pc+diff//4
                instr=f'.JAL .x0 {diff%(1<<21)}#21'
            elif op==0x37:
                instr=f'.LUI .x{rd} {x>>12}#20';new=f'({s}.setReg .x{rd} {x&0xfffff000}#64)'
            elif op==3:
                assert f==4 and a==31;addr=4096+imm;instr=f'.LBU .x{rd} .x31 {ii}#12'
                new=f'({s}.setReg .x{rd} (({s}.getByte {addr}#64).zeroExtend 64))'
            elif op==0x23:
                off=(x>>25)<<5|(x>>7&31);assert f==0 and a==31;addr=4096+sx(off,12);instr=f'.SB .x31 .x{b} {off}#12'
                new=f'({s}.setByte {addr}#64 (({r(b)}).truncate 8))'
            elif op==0x13:
                mn={0:'ADDI',1:'SLLI',5:'SRLI',7:'ANDI'}[f];width=6 if f in (1,5) else 12;instr=f'.{mn} .x{rd} .x{a} {ii}#{width}'
                if a==0 and f==0 and ii==0:v='0#64'
                else:v='('+r(a)+{1:' <<< ',5:' >>> ',7:' &&& '}[f]+str(ii)+('#64' if f==7 else '')+')'
                new=f'({s}.setReg .x{rd} {v})'
            elif op==0x33:
                assert f==6 and x>>25==0;instr=f'.OR .x{rd} .x{a} .x{b}';new=f'({s}.setReg .x{rd} ({r(a)} ||| {r(b)}))'
            else:raise ValueError(hex(x))
            out.append(f'def {name_o} (s : MachineState) := {new}.setPC {4096+4*nx}#64')
            lab=tag+'_fetch'+str(j);step=tag+'_step'+str(j)
            out.append(f'private theorem {lab} (s : MachineState) : fetch {name} ({name_i} s)=some (.base ({instr})) := fetch_literal (a := {4096+4*pc}#64) (k := {pc}) (w := 0x{x:08x}#32) rfl (by decide) (by decide) (by decide) rfl')
            effect='by rfl'
            if op in (3,0x23):
                args=f'.x{rd} .x31 {ii}#12' if op==3 else f'.x31 .x{b} {off}#12'
                nm='lbu_effect' if op==3 else 'sb_effect'
                effect=f'{nm} ({name_i} s) {args} {addr}#64 (by rw [show ({name_i} s).getReg .x31=4096#64 from rfl]; decide) (by decide)'
            if op==0x6f:
                immediate=diff%(1<<21)
                effect=f'by change some (({name_i} s).setPC (({name_i} s).pc + signExtend21 {immediate}#21)) = some (({name_i} s).setPC {4096+4*nx}#64); rw [show ({name_i} s).pc={4096+4*pc}#64 from rfl,show {4096+4*pc}#64 + signExtend21 {immediate}#21={4096+4*nx}#64 by decide]'
            out.append(f'private theorem {step} (s : MachineState) : ordinaryStep ({name_i} s) (.base ({instr})) = some ({name_o} s) := {effect}')
            hs.append((name_i,name_o,instr,lab,step))
        n=len(pcs)
        out.append(f'theorem {tag}_path (s : MachineState) : Steps {name} ({tag}0 s) {n} {n} ({tag}{n} s) := by')
        for j,(before,after,ins,lab,step) in enumerate(hs):
            left=n-j-1
            out.append(f'  refine Steps.step ({lab} s) ({step} s) (k := {left}) (c := {left}) ?_')
        out.append('  exact Steps.refl _');claims.append(tag+'_path')
        if name=='verify':
            out.append(f'theorem vr_handoff_pc (s : MachineState) : (vr{n} s).pc = 4100#64 := rfl')
            out.append(f'theorem vr_handoff_regs (s : MachineState) (r : Reg) : (vr{n} s).getReg r =\n    (if r = .x5 then 4096#64 else if r = .x6 ∨ r = .x7 ∨ r = .x31 then 0#64 else s.getReg r) := by cases r <;> rfl')
            claims+=['vr_handoff_pc','vr_handoff_regs']
        else:
            out.append(f'theorem sg_halt (s : MachineState) : fetch sign (sg{n} s) = some (.base .ECALL) ∧ (sg{n} s).getReg .x5 = s.getReg .x5 ∧ (sg{n} s).getReg .x10 = s.getReg .x10 := ⟨fetch_literal (a := {4096+4*end}#64) (k := {end}) (w := 0x00000073#32) rfl (by decide) (by decide) (by decide) rfl,rfl,rfl⟩')
            claims+=['sg_halt']
    out.append('end '+NS);return '\n\n'.join(out)+'\n',claims
def main():
    p=argparse.ArgumentParser();p.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');p.add_argument('--emit',type=Path);p.add_argument('--receipt',type=Path);a=p.parse_args()
    s,claims=program()
    if a.emit:a.emit.write_text(s)
    else:assert s==(LOCAL/'Adapters.lean').read_text()
    cache,compile,r=build(str(a.lean.resolve()),include_semantics=True)
    with tarfile.open(ARCH) as t:steps=decl(get(t,'Wct5/Machine/Rv.lean').decode(),'Steps')
    compile(RVN,'import ShrincsGolf.Riscv\nnamespace '+RVN+'\nopen RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv\n'+steps+'end '+RVN+'\n')
    compile(NS+'.Adapters',s,claims)
    r.update(verified_adapter_source_sha256=sha(s.encode()),steps_source_sha256=sha(steps.encode()),scope='The 11 ordinary signing steps up to its successful HALT and the 15 ordinary verification steps to the original word 1 are proved with the exact upstream WCT5 Steps relation, organizer fetch and ordinaryStep, pinned RV64 execution semantics and all original raw words. Checks every verifier handoff register and the signer HALT ABI. Pure/wire postconditions and full program refinement are separate.')
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps({'adapter_theorems':len(claims),'total_native_machine_theorems':len(r['theorems']),'official_checker':False}))
if __name__=='__main__':main()
