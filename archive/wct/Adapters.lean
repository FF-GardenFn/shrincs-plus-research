import ShrincsGolfCandidate.WctCompact.Sign

import ShrincsGolfCandidate.WctCompact.Verify

import ShrincsGolfCandidate.Wct5.Machine.Rv

namespace ShrincsGolfCandidate.WctCompact

open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.Wct5.Machine.Rv

set_option maxRecDepth 16384

set_option maxHeartbeats 5000000

theorem fetch_literal {im : Image} {s : MachineState} {i : Instruction} {w : BitVec 32}
    {a : Word} {k : Nat} (hp : s.pc=a) (hg : 4096≤a.toNat ∧ a.toNat%4=0)
    (hk : (a.toNat-4096)/4=k) (hw : im.code[k]?=some w) (hd : decodeInstruction w=some i) :
    fetch im s=some i := by
  unfold fetch
  rw [hp,if_pos hg,hk,hw]
  exact hd

theorem lbu_effect (s : MachineState) (rd rs : Reg) (off : BitVec 12) (addr : Word)
    (ha : s.getReg rs + signExtend12 off = addr) (hv : accessValid addr 1 = true) :
    ordinaryStep s (.base (.LBU rd rs off)) = some ((s.setReg rd ((s.getByte addr).zeroExtend 64)).setPC (s.pc+4)) := by
  simp only [ordinaryStep,memoryArgumentsValid,memAccess,ha,hv,if_true,execInstrBr]
theorem sb_effect (s : MachineState) (rs rd : Reg) (off : BitVec 12) (addr : Word)
    (ha : s.getReg rs + signExtend12 off = addr) (hv : accessValid addr 1 = true) :
    ordinaryStep s (.base (.SB rs rd off)) = some ((s.setByte addr ((s.getReg rd).truncate 8)).setPC (s.pc+4)) := by
  simp only [ordinaryStep,memoryArgumentsValid,memAccess,ha,hv,if_true,execInstrBr]

def sg0 (s : MachineState) := s.setPC 4920#64

def sg1 (s : MachineState) := (sg0 s).setPC 6412#64

private theorem sg_fetch0 (s : MachineState) : fetch sign (sg0 s)=some (.base (.JAL .x0 1492#21)) := fetch_literal (a := 4920#64) (k := 206) (w := 0x5d40006f#32) rfl (by decide) (by decide) (by decide) rfl

private theorem sg_step0 (s : MachineState) : ordinaryStep (sg0 s) (.base (.JAL .x0 1492#21)) = some (sg1 s) := by change some ((sg0 s).setPC ((sg0 s).pc + signExtend21 1492#21)) = some ((sg0 s).setPC 6412#64); rw [show (sg0 s).pc=4920#64 from rfl,show 4920#64 + signExtend21 1492#21=6412#64 by decide]

def sg2 (s : MachineState) := ((sg1 s).setReg .x31 4096#64).setPC 6416#64

private theorem sg_fetch1 (s : MachineState) : fetch sign (sg1 s)=some (.base (.LUI .x31 1#20)) := fetch_literal (a := 6412#64) (k := 579) (w := 0x00001fb7#32) rfl (by decide) (by decide) (by decide) rfl

private theorem sg_step1 (s : MachineState) : ordinaryStep (sg1 s) (.base (.LUI .x31 1#20)) = some (sg2 s) := by rfl

def sg3 (s : MachineState) := ((sg2 s).setReg .x6 (((sg2 s).getByte 3659#64).zeroExtend 64)).setPC 6420#64

private theorem sg_fetch2 (s : MachineState) : fetch sign (sg2 s)=some (.base (.LBU .x6 .x31 3659#12)) := fetch_literal (a := 6416#64) (k := 580) (w := 0xe4bfc303#32) rfl (by decide) (by decide) (by decide) rfl

private theorem sg_step2 (s : MachineState) : ordinaryStep (sg2 s) (.base (.LBU .x6 .x31 3659#12)) = some (sg3 s) := lbu_effect (sg2 s) .x6 .x31 3659#12 3659#64 (by rw [show (sg2 s).getReg .x31=4096#64 from rfl]; decide) (by decide)

def sg4 (s : MachineState) := ((sg3 s).setReg .x7 (((sg3 s).getByte 3663#64).zeroExtend 64)).setPC 6424#64

private theorem sg_fetch3 (s : MachineState) : fetch sign (sg3 s)=some (.base (.LBU .x7 .x31 3663#12)) := fetch_literal (a := 6420#64) (k := 581) (w := 0xe4ffc383#32) rfl (by decide) (by decide) (by decide) rfl

private theorem sg_step3 (s : MachineState) : ordinaryStep (sg3 s) (.base (.LBU .x7 .x31 3663#12)) = some (sg4 s) := lbu_effect (sg3 s) .x7 .x31 3663#12 3663#64 (by rw [show (sg3 s).getReg .x31=4096#64 from rfl]; decide) (by decide)

def sg5 (s : MachineState) := ((sg4 s).setReg .x6 ((sg4 s).getReg .x6 &&& 223#64)).setPC 6428#64

private theorem sg_fetch4 (s : MachineState) : fetch sign (sg4 s)=some (.base (.ANDI .x6 .x6 223#12)) := fetch_literal (a := 6424#64) (k := 582) (w := 0x0df37313#32) rfl (by decide) (by decide) (by decide) rfl

private theorem sg_step4 (s : MachineState) : ordinaryStep (sg4 s) (.base (.ANDI .x6 .x6 223#12)) = some (sg5 s) := by rfl

def sg6 (s : MachineState) := ((sg5 s).setReg .x7 ((sg5 s).getReg .x7 &&& 1#64)).setPC 6432#64

private theorem sg_fetch5 (s : MachineState) : fetch sign (sg5 s)=some (.base (.ANDI .x7 .x7 1#12)) := fetch_literal (a := 6428#64) (k := 583) (w := 0x0013f393#32) rfl (by decide) (by decide) (by decide) rfl

private theorem sg_step5 (s : MachineState) : ordinaryStep (sg5 s) (.base (.ANDI .x7 .x7 1#12)) = some (sg6 s) := by rfl

def sg7 (s : MachineState) := ((sg6 s).setReg .x7 ((sg6 s).getReg .x7 <<< 5)).setPC 6436#64

private theorem sg_fetch6 (s : MachineState) : fetch sign (sg6 s)=some (.base (.SLLI .x7 .x7 5#6)) := fetch_literal (a := 6432#64) (k := 584) (w := 0x00539393#32) rfl (by decide) (by decide) (by decide) rfl

private theorem sg_step6 (s : MachineState) : ordinaryStep (sg6 s) (.base (.SLLI .x7 .x7 5#6)) = some (sg7 s) := by rfl

def sg8 (s : MachineState) := ((sg7 s).setReg .x6 ((sg7 s).getReg .x6 ||| (sg7 s).getReg .x7)).setPC 6440#64

private theorem sg_fetch7 (s : MachineState) : fetch sign (sg7 s)=some (.base (.OR .x6 .x6 .x7)) := fetch_literal (a := 6436#64) (k := 585) (w := 0x00736333#32) rfl (by decide) (by decide) (by decide) rfl

private theorem sg_step7 (s : MachineState) : ordinaryStep (sg7 s) (.base (.OR .x6 .x6 .x7)) = some (sg8 s) := by rfl

def sg9 (s : MachineState) := ((sg8 s).setByte 3659#64 (((sg8 s).getReg .x6).truncate 8)).setPC 6444#64

private theorem sg_fetch8 (s : MachineState) : fetch sign (sg8 s)=some (.base (.SB .x31 .x6 3659#12)) := fetch_literal (a := 6440#64) (k := 586) (w := 0xe46f85a3#32) rfl (by decide) (by decide) (by decide) rfl

private theorem sg_step8 (s : MachineState) : ordinaryStep (sg8 s) (.base (.SB .x31 .x6 3659#12)) = some (sg9 s) := sb_effect (sg8 s) .x31 .x6 3659#12 3659#64 (by rw [show (sg8 s).getReg .x31=4096#64 from rfl]; decide) (by decide)

def sg10 (s : MachineState) := ((sg9 s).setReg .x6 (((sg9 s).getByte 3678#64).zeroExtend 64)).setPC 6448#64

private theorem sg_fetch9 (s : MachineState) : fetch sign (sg9 s)=some (.base (.LBU .x6 .x31 3678#12)) := fetch_literal (a := 6444#64) (k := 587) (w := 0xe5efc303#32) rfl (by decide) (by decide) (by decide) rfl

private theorem sg_step9 (s : MachineState) : ordinaryStep (sg9 s) (.base (.LBU .x6 .x31 3678#12)) = some (sg10 s) := lbu_effect (sg9 s) .x6 .x31 3678#12 3678#64 (by rw [show (sg9 s).getReg .x31=4096#64 from rfl]; decide) (by decide)

def sg11 (s : MachineState) := ((sg10 s).setByte 3663#64 (((sg10 s).getReg .x6).truncate 8)).setPC 6452#64

private theorem sg_fetch10 (s : MachineState) : fetch sign (sg10 s)=some (.base (.SB .x31 .x6 3663#12)) := fetch_literal (a := 6448#64) (k := 588) (w := 0xe46f87a3#32) rfl (by decide) (by decide) (by decide) rfl

private theorem sg_step10 (s : MachineState) : ordinaryStep (sg10 s) (.base (.SB .x31 .x6 3663#12)) = some (sg11 s) := sb_effect (sg10 s) .x31 .x6 3663#12 3663#64 (by rw [show (sg10 s).getReg .x31=4096#64 from rfl]; decide) (by decide)

theorem sg_path (s : MachineState) : Steps sign (sg0 s) 11 11 (sg11 s) := by

  refine Steps.step (sg_fetch0 s) (sg_step0 s) (k := 10) (c := 10) ?_

  refine Steps.step (sg_fetch1 s) (sg_step1 s) (k := 9) (c := 9) ?_

  refine Steps.step (sg_fetch2 s) (sg_step2 s) (k := 8) (c := 8) ?_

  refine Steps.step (sg_fetch3 s) (sg_step3 s) (k := 7) (c := 7) ?_

  refine Steps.step (sg_fetch4 s) (sg_step4 s) (k := 6) (c := 6) ?_

  refine Steps.step (sg_fetch5 s) (sg_step5 s) (k := 5) (c := 5) ?_

  refine Steps.step (sg_fetch6 s) (sg_step6 s) (k := 4) (c := 4) ?_

  refine Steps.step (sg_fetch7 s) (sg_step7 s) (k := 3) (c := 3) ?_

  refine Steps.step (sg_fetch8 s) (sg_step8 s) (k := 2) (c := 2) ?_

  refine Steps.step (sg_fetch9 s) (sg_step9 s) (k := 1) (c := 1) ?_

  refine Steps.step (sg_fetch10 s) (sg_step10 s) (k := 0) (c := 0) ?_

  exact Steps.refl _

theorem sg_halt (s : MachineState) : fetch sign (sg11 s) = some (.base .ECALL) ∧ (sg11 s).getReg .x5 = s.getReg .x5 ∧ (sg11 s).getReg .x10 = s.getReg .x10 := ⟨fetch_literal (a := 6452#64) (k := 589) (w := 0x00000073#32) rfl (by decide) (by decide) (by decide) rfl,rfl,rfl⟩

def vr0 (s : MachineState) := s.setPC 4096#64

def vr1 (s : MachineState) := (vr0 s).setPC 5988#64

private theorem vr_fetch0 (s : MachineState) : fetch verify (vr0 s)=some (.base (.JAL .x0 1892#21)) := fetch_literal (a := 4096#64) (k := 0) (w := 0x7640006f#32) rfl (by decide) (by decide) (by decide) rfl

private theorem vr_step0 (s : MachineState) : ordinaryStep (vr0 s) (.base (.JAL .x0 1892#21)) = some (vr1 s) := by change some ((vr0 s).setPC ((vr0 s).pc + signExtend21 1892#21)) = some ((vr0 s).setPC 5988#64); rw [show (vr0 s).pc=4096#64 from rfl,show 4096#64 + signExtend21 1892#21=5988#64 by decide]

def vr2 (s : MachineState) := ((vr1 s).setReg .x31 4096#64).setPC 5992#64

private theorem vr_fetch1 (s : MachineState) : fetch verify (vr1 s)=some (.base (.LUI .x31 1#20)) := fetch_literal (a := 5988#64) (k := 473) (w := 0x00001fb7#32) rfl (by decide) (by decide) (by decide) rfl

private theorem vr_step1 (s : MachineState) : ordinaryStep (vr1 s) (.base (.LUI .x31 1#20)) = some (vr2 s) := by rfl

def vr3 (s : MachineState) := ((vr2 s).setReg .x6 (((vr2 s).getByte 3659#64).zeroExtend 64)).setPC 5996#64

private theorem vr_fetch2 (s : MachineState) : fetch verify (vr2 s)=some (.base (.LBU .x6 .x31 3659#12)) := fetch_literal (a := 5992#64) (k := 474) (w := 0xe4bfc303#32) rfl (by decide) (by decide) (by decide) rfl

private theorem vr_step2 (s : MachineState) : ordinaryStep (vr2 s) (.base (.LBU .x6 .x31 3659#12)) = some (vr3 s) := lbu_effect (vr2 s) .x6 .x31 3659#12 3659#64 (by rw [show (vr2 s).getReg .x31=4096#64 from rfl]; decide) (by decide)

def vr4 (s : MachineState) := ((vr3 s).setReg .x7 (((vr3 s).getByte 3663#64).zeroExtend 64)).setPC 6000#64

private theorem vr_fetch3 (s : MachineState) : fetch verify (vr3 s)=some (.base (.LBU .x7 .x31 3663#12)) := fetch_literal (a := 5996#64) (k := 475) (w := 0xe4ffc383#32) rfl (by decide) (by decide) (by decide) rfl

private theorem vr_step3 (s : MachineState) : ordinaryStep (vr3 s) (.base (.LBU .x7 .x31 3663#12)) = some (vr4 s) := lbu_effect (vr3 s) .x7 .x31 3663#12 3663#64 (by rw [show (vr3 s).getReg .x31=4096#64 from rfl]; decide) (by decide)

def vr5 (s : MachineState) := ((vr4 s).setByte 3678#64 (((vr4 s).getReg .x7).truncate 8)).setPC 6004#64

private theorem vr_fetch4 (s : MachineState) : fetch verify (vr4 s)=some (.base (.SB .x31 .x7 3678#12)) := fetch_literal (a := 6000#64) (k := 476) (w := 0xe47f8f23#32) rfl (by decide) (by decide) (by decide) rfl

private theorem vr_step4 (s : MachineState) : ordinaryStep (vr4 s) (.base (.SB .x31 .x7 3678#12)) = some (vr5 s) := sb_effect (vr4 s) .x31 .x7 3678#12 3678#64 (by rw [show (vr4 s).getReg .x31=4096#64 from rfl]; decide) (by decide)

def vr6 (s : MachineState) := ((vr5 s).setReg .x7 ((vr5 s).getReg .x6 >>> 5)).setPC 6008#64

private theorem vr_fetch5 (s : MachineState) : fetch verify (vr5 s)=some (.base (.SRLI .x7 .x6 5#6)) := fetch_literal (a := 6004#64) (k := 477) (w := 0x00535393#32) rfl (by decide) (by decide) (by decide) rfl

private theorem vr_step5 (s : MachineState) : ordinaryStep (vr5 s) (.base (.SRLI .x7 .x6 5#6)) = some (vr6 s) := by rfl

def vr7 (s : MachineState) := ((vr6 s).setReg .x7 ((vr6 s).getReg .x7 &&& 1#64)).setPC 6012#64

private theorem vr_fetch6 (s : MachineState) : fetch verify (vr6 s)=some (.base (.ANDI .x7 .x7 1#12)) := fetch_literal (a := 6008#64) (k := 478) (w := 0x0013f393#32) rfl (by decide) (by decide) (by decide) rfl

private theorem vr_step6 (s : MachineState) : ordinaryStep (vr6 s) (.base (.ANDI .x7 .x7 1#12)) = some (vr7 s) := by rfl

def vr8 (s : MachineState) := ((vr7 s).setByte 3663#64 (((vr7 s).getReg .x7).truncate 8)).setPC 6016#64

private theorem vr_fetch7 (s : MachineState) : fetch verify (vr7 s)=some (.base (.SB .x31 .x7 3663#12)) := fetch_literal (a := 6012#64) (k := 479) (w := 0xe47f87a3#32) rfl (by decide) (by decide) (by decide) rfl

private theorem vr_step7 (s : MachineState) : ordinaryStep (vr7 s) (.base (.SB .x31 .x7 3663#12)) = some (vr8 s) := sb_effect (vr7 s) .x31 .x7 3663#12 3663#64 (by rw [show (vr7 s).getReg .x31=4096#64 from rfl]; decide) (by decide)

def vr9 (s : MachineState) := ((vr8 s).setReg .x6 ((vr8 s).getReg .x6 &&& 223#64)).setPC 6020#64

private theorem vr_fetch8 (s : MachineState) : fetch verify (vr8 s)=some (.base (.ANDI .x6 .x6 223#12)) := fetch_literal (a := 6016#64) (k := 480) (w := 0x0df37313#32) rfl (by decide) (by decide) (by decide) rfl

private theorem vr_step8 (s : MachineState) : ordinaryStep (vr8 s) (.base (.ANDI .x6 .x6 223#12)) = some (vr9 s) := by rfl

def vr10 (s : MachineState) := ((vr9 s).setByte 3659#64 (((vr9 s).getReg .x6).truncate 8)).setPC 6024#64

private theorem vr_fetch9 (s : MachineState) : fetch verify (vr9 s)=some (.base (.SB .x31 .x6 3659#12)) := fetch_literal (a := 6020#64) (k := 481) (w := 0xe46f85a3#32) rfl (by decide) (by decide) (by decide) rfl

private theorem vr_step9 (s : MachineState) : ordinaryStep (vr9 s) (.base (.SB .x31 .x6 3659#12)) = some (vr10 s) := sb_effect (vr9 s) .x31 .x6 3659#12 3659#64 (by rw [show (vr9 s).getReg .x31=4096#64 from rfl]; decide) (by decide)

def vr11 (s : MachineState) := ((vr10 s).setReg .x6 0#64).setPC 6028#64

private theorem vr_fetch10 (s : MachineState) : fetch verify (vr10 s)=some (.base (.ADDI .x6 .x0 0#12)) := fetch_literal (a := 6024#64) (k := 482) (w := 0x00000313#32) rfl (by decide) (by decide) (by decide) rfl

private theorem vr_step10 (s : MachineState) : ordinaryStep (vr10 s) (.base (.ADDI .x6 .x0 0#12)) = some (vr11 s) := by rfl

def vr12 (s : MachineState) := ((vr11 s).setReg .x7 0#64).setPC 6032#64

private theorem vr_fetch11 (s : MachineState) : fetch verify (vr11 s)=some (.base (.ADDI .x7 .x0 0#12)) := fetch_literal (a := 6028#64) (k := 483) (w := 0x00000393#32) rfl (by decide) (by decide) (by decide) rfl

private theorem vr_step11 (s : MachineState) : ordinaryStep (vr11 s) (.base (.ADDI .x7 .x0 0#12)) = some (vr12 s) := by rfl

def vr13 (s : MachineState) := ((vr12 s).setReg .x31 0#64).setPC 6036#64

private theorem vr_fetch12 (s : MachineState) : fetch verify (vr12 s)=some (.base (.ADDI .x31 .x0 0#12)) := fetch_literal (a := 6032#64) (k := 484) (w := 0x00000f93#32) rfl (by decide) (by decide) (by decide) rfl

private theorem vr_step12 (s : MachineState) : ordinaryStep (vr12 s) (.base (.ADDI .x31 .x0 0#12)) = some (vr13 s) := by rfl

def vr14 (s : MachineState) := ((vr13 s).setReg .x5 4096#64).setPC 6040#64

private theorem vr_fetch13 (s : MachineState) : fetch verify (vr13 s)=some (.base (.LUI .x5 1#20)) := fetch_literal (a := 6036#64) (k := 485) (w := 0x000012b7#32) rfl (by decide) (by decide) (by decide) rfl

private theorem vr_step13 (s : MachineState) : ordinaryStep (vr13 s) (.base (.LUI .x5 1#20)) = some (vr14 s) := by rfl

def vr15 (s : MachineState) := (vr14 s).setPC 4100#64

private theorem vr_fetch14 (s : MachineState) : fetch verify (vr14 s)=some (.base (.JAL .x0 2095212#21)) := fetch_literal (a := 6040#64) (k := 486) (w := 0x86dff06f#32) rfl (by decide) (by decide) (by decide) rfl

private theorem vr_step14 (s : MachineState) : ordinaryStep (vr14 s) (.base (.JAL .x0 2095212#21)) = some (vr15 s) := by change some ((vr14 s).setPC ((vr14 s).pc + signExtend21 2095212#21)) = some ((vr14 s).setPC 4100#64); rw [show (vr14 s).pc=6040#64 from rfl,show 6040#64 + signExtend21 2095212#21=4100#64 by decide]

theorem vr_path (s : MachineState) : Steps verify (vr0 s) 15 15 (vr15 s) := by

  refine Steps.step (vr_fetch0 s) (vr_step0 s) (k := 14) (c := 14) ?_

  refine Steps.step (vr_fetch1 s) (vr_step1 s) (k := 13) (c := 13) ?_

  refine Steps.step (vr_fetch2 s) (vr_step2 s) (k := 12) (c := 12) ?_

  refine Steps.step (vr_fetch3 s) (vr_step3 s) (k := 11) (c := 11) ?_

  refine Steps.step (vr_fetch4 s) (vr_step4 s) (k := 10) (c := 10) ?_

  refine Steps.step (vr_fetch5 s) (vr_step5 s) (k := 9) (c := 9) ?_

  refine Steps.step (vr_fetch6 s) (vr_step6 s) (k := 8) (c := 8) ?_

  refine Steps.step (vr_fetch7 s) (vr_step7 s) (k := 7) (c := 7) ?_

  refine Steps.step (vr_fetch8 s) (vr_step8 s) (k := 6) (c := 6) ?_

  refine Steps.step (vr_fetch9 s) (vr_step9 s) (k := 5) (c := 5) ?_

  refine Steps.step (vr_fetch10 s) (vr_step10 s) (k := 4) (c := 4) ?_

  refine Steps.step (vr_fetch11 s) (vr_step11 s) (k := 3) (c := 3) ?_

  refine Steps.step (vr_fetch12 s) (vr_step12 s) (k := 2) (c := 2) ?_

  refine Steps.step (vr_fetch13 s) (vr_step13 s) (k := 1) (c := 1) ?_

  refine Steps.step (vr_fetch14 s) (vr_step14 s) (k := 0) (c := 0) ?_

  exact Steps.refl _

theorem vr_handoff_pc (s : MachineState) : (vr15 s).pc = 4100#64 := rfl

theorem vr_handoff_regs (s : MachineState) (r : Reg) : (vr15 s).getReg r =
    (if r = .x5 then 4096#64 else if r = .x6 ∨ r = .x7 ∨ r = .x31 then 0#64 else s.getReg r) := by cases r <;> rfl

end ShrincsGolfCandidate.WctCompact
