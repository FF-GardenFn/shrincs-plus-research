import ShrincsGolfCandidate.M167_2832.Machine.Rodata

/-! Instruction slices used by the sign entry proof. Reuse the linked image's checked
    code ranges; the local lists below specify the exact operands expected by the simulation. -/
namespace ShrincsGolfCandidate.M167_2832.Machine.SVSignCode
open ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Base

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

abbrev rowImage := ShrincsGolfCandidate.M167_2822.Machine.SVImages.signImage

private theorem onRowImage {pc : BitVec 64} {code : List (BitVec 32)}
    (h : CodeAt Images.signImage pc code) : CodeAt rowImage pc code :=
  (congrArg (fun image => CodeAt image pc code) Images.signImage_eq).mp h

theorem onLinkedImage {pc : BitVec 64} {code : List (BitVec 32)}
    (h : CodeAt rowImage pc code) : CodeAt Images.signImage pc code :=
  (congrArg (fun image => CodeAt image pc code) Images.signImage_eq).mpr h

def startCode : List (BitVec 32) := [
  0x00000513#32, 0x4b40206f#32, 0x00050437#32, 0x010004b7#32, 0xdf048493#32, 0x0304b903#32,
  0x000019b7#32, 0x38098993#32, 0x04043503#32, 0x04843583#32, 0x00090613#32, 0x1cd000ef#32,
  0x00c9b023#32, 0x00a9b823#32, 0x00b9bc23#32, 0x06043503#32, 0x06843583#32, 0x00090613#32,
  0x1b1000ef#32, 0x00c9b423#32, 0x02a9b023#32, 0x02b9b423#32, 0x00010537#32, 0x00b00593#32,
  0x02b00613#32, 0x1a200693#32, 0x4ad000ef#32, 0x00028537#32, 0x00b00593#32, 0x03500613#32,
  0x1d700693#32, 0x499000ef#32, 0x571000ef#32, 0x00001537#32, 0x00200293#32, 0x00553023#32,
  0x00003303#32, 0x00803383#32, 0x00653423#32, 0x00753823#32, 0x03003303#32, 0x00653c23#32,
  0x03803303#32, 0x02653023#32, 0x04003303#32, 0x02653423#32, 0x04803303#32, 0x02653823#32,
  0x02053c23#32, 0x00000293#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32,
  0x00063403#32, 0x00863483#32, 0x02049493#32, 0x0204d493#32, 0x00000913#32, 0x040009b7#32,
  0x00000a13#32, 0x00001ab7#32, 0x380a8a93#32, 0x000abb03#32, 0x008abb83#32, 0x00001537#32,
  0x00300293#32, 0x00553023#32, 0x03003303#32, 0x00653c23#32, 0x03803303#32, 0x02653023#32,
  0x04003303#32, 0x02653423#32, 0x04803303#32, 0x02653823#32, 0x02053c23#32, 0x01240333#32,
  0x008333b3#32, 0x007483b3#32, 0x02039393#32, 0x0203d393#32, 0x00001537#32, 0x00653423#32,
  0x00753823#32, 0x00000293#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32,
  0x159000ef#32, 0x14050463#32, 0x00865293#32, 0x00029663#32, 0x13759e63#32, 0x0080006f#32,
  0x13659a63#32, 0x00665313#32, 0x00331313#32, 0x000603b7#32, 0x00638333#32, 0x00033e03#32,
  0x00ce5e33#32, 0x001e7e13#32, 0x100e1a63#32, 0x00961e93#32, 0x00deeeb3#32, 0x006ed313#32,
  0x00331313#32, 0x000613b7#32, 0x00638333#32, 0x00033e03#32, 0x01de5e33#32, 0x001e7e13#32,
  0x0e0e1663#32, 0x00060c13#32, 0x00068c93#32, 0x01240333#32, 0x008333b3#32, 0x007483b3#32,
  0x02039393#32, 0x0203d393#32, 0x000012b7#32, 0x06028293#32, 0x0062b023#32, 0x0072b423#32,
  0x008c5293#32, 0x00029863#32, 0x020ab303#32, 0x028ab383#32, 0x00c0006f#32, 0x010ab303#32,
  0x018ab383#32, 0x000012b7#32, 0x09028293#32, 0x0062b023#32, 0x0072b423#32, 0x00058513#32,
  0x139000ef#32, 0x51c010ef#32, 0x2d5010ef#32, 0x08054a63#32, 0x00300293#32, 0x02551663#32,
  0x006c5313#32, 0x00331313#32, 0x000603b7#32, 0x00638333#32, 0x00033e03#32, 0x00100e93#32,
  0x018e9eb3#32, 0x01de6e33#32, 0x01c33023#32, 0x0380006f#32, 0x00200293#32, 0x02551863#32,
  0x009c1e93#32, 0x019eeeb3#32, 0x006ed313#32, 0x00331313#32, 0x000613b7#32, 0x00638333#32,
  0x00033e03#32, 0x00100f13#32, 0x01df1f33#32, 0x01ee6e33#32, 0x01c33023#32, 0x001a0a13#32,
  0x01300293#32, 0x0142ec63#32, 0x00190913#32, 0xe5396ce3#32, 0x00c0006f#32, 0x00190913#32,
  0xe7396ee3#32, 0x00100293#32, 0x00100513#32, 0x00000073#32, 0x3c80206f#32, 0x00100293#32,
  0x00000513#32, 0x00000073#32]

theorem codeAt_startCode : CodeAt rowImage 0x1000#64 startCode :=
  onRowImage AutoLayout.codeAt_SG_sg_start

theorem data_length : rowImage.data.length = 1040 := Rodata.rodataBytes_length

def cumCode : List (BitVec 32) := [
  0x00040537#32, 0x00053023#32, 0x00053423#32, 0x00000593#32, 0x00000613#32, 0x000266b7#32,
  0x20068693#32, 0x00024737#32, 0x0b870713#32, 0x000277b7#32, 0xf1078793#32, 0x00025837#32,
  0xdc880813#32, 0x1a300893#32, 0x00b00f93#32, 0x0006b283#32, 0x0007b303#32, 0x00083383#32,
  0x03f383b3#32, 0x00730e33#32, 0x03c28eb3#32, 0x03c2bf33#32, 0x01d585b3#32, 0x01d5beb3#32,
  0x01e60633#32, 0x01d60633#32, 0x00b53823#32, 0x00c53c23#32, 0x00073283#32, 0x03f282b3#32,
  0x02628eb3#32, 0x0262bf33#32, 0x01d585b3#32, 0x01d5beb3#32, 0x01e60633#32, 0x01d60633#32,
  0x02b53023#32, 0x02c53423#32, 0x02050513#32, 0x00868693#32, 0x00870713#32, 0xff878793#32,
  0xff880813#32, 0xfff88893#32, 0xf80896e3#32, 0x00008067#32]

theorem codeAt_cumCode : CodeAt rowImage 0x1df0#64 cumCode :=
  onRowImage AutoLayout.codeAt_SG_build_cum_a

def entryJump : List (BitVec 32) := [
  0x4b40206f#32
]

theorem codeAt_entryJump : CodeAt rowImage 0x1004#64 entryJump :=
  CodeAt.sub codeAt_startCode 1 1 (by decide)

def setup418 : List (BitVec 32) := [
  0x1a200693#32
]

theorem codeAt_setup418 : CodeAt rowImage 0x1064#64 setup418 :=
  CodeAt.sub codeAt_startCode 25 1 (by decide)

def finishJump : List (BitVec 32) := [
  0x3c80206f#32
]

theorem codeAt_finishJump : CodeAt rowImage 0x12c8#64 finishJump :=
  CodeAt.sub codeAt_startCode 178 1 (by decide)

def topCode : List (BitVec 32) := [
  0xb70fe0ef#32, 0x00050e37#32, 0x00000713#32, 0x00000893#32, 0x040e3503#32, 0x048e3583#32,
  0x09c000ef#32, 0x00028f93#32, 0x060e3503#32, 0x068e3583#32, 0x08c000ef#32, 0x09f28263#32,
  0x1e0e3f03#32, 0x00100e93#32, 0x60033537#32, 0x20050513#32, 0x00000593#32, 0x1c0e3603#32,
  0x1c8e3683#32, 0x01df47b3#32, 0x1e8e3803#32, 0xe31fd0ef#32, 0xdf9fd0ef#32, 0x00050793#32,
  0x00058813#32, 0x70013537#32, 0x20050513#32, 0x00000593#32, 0x0c0e3603#32, 0x0c8e3683#32,
  0xe0dfd0ef#32, 0xdd5fd0ef#32, 0x034000ef#32, 0x01f28a63#32, 0x001e8e93#32, 0x00fed293#32,
  0xfa0284e3#32, 0xd71fd06f#32, 0x01df4f33#32, 0x1fee3023#32, 0x0efe3023#32, 0x0f0e3423#32,
  0x06ae3023#32, 0x06be3423#32, 0xaa1fd06f#32, 0x0a100393#32, 0x027572b3#32, 0x0275f333#32,
  0x07900693#32, 0x02d30333#32, 0x006282b3#32, 0x0272f2b3#32, 0x00008067#32
]

theorem codeAt_topCode : CodeAt rowImage 0x34b8#64 topCode :=
  onRowImage (CodeAt.sub AutoLayout.codeAt_SG_tail 0 53 (by decide))

def dispatchCode : List (BitVec 32) := [
  0x00150293#32, 0x00028463#32, 0xc25fd06f#32
]

theorem codeAt_dispatchCode : CodeAt rowImage 0x3690#64 dispatchCode :=
  onRowImage AutoLayout.codeAt_SG_finish_attempt

def packCode : List (BitVec 32) := [
  0x00001f37#32, 0x090f3503#32, 0x098f3583#32, 0x0a100613#32, 0xb4cfe0ef#32, 0x03855293#32,
  0x00859593#32, 0x0055e5b3#32, 0x00851513#32, 0x08af3823#32, 0x08bf3c23#32, 0xa3dff0ef#32
]

theorem codeAt_packCode : CodeAt rowImage 0x369c#64 packCode :=
  onRowImage AutoLayout.codeAt_SG_pack_compact

def spliceCode : List (BitVec 32) := [
  0x000012b7#32, 0x8de28293#32, 0x08628313#32, 0x0012c383#32, 0x00728023#32, 0x00128293#32,
  0xfe629ae3#32, 0x0ef28313#32, 0x0022c383#32, 0x00728023#32, 0x00128293#32, 0xfe629ae3#32,
  0x10328313#32, 0x0032c383#32, 0x00728023#32, 0x00128293#32, 0xfe629ae3#32, 0xbbdfd06f#32
]

theorem codeAt_spliceCode : CodeAt rowImage 0x36cc#64 spliceCode :=
  onRowImage (CodeAt.sub AutoLayout.codeAt_SG_tail 133 18 (by decide))

open ShrincsGolf RiscvZkvm.Rv64

theorem call_at {image : Image} {base pc target ra : Word} {code : List (BitVec 32)} (idx : Nat)
    (hcode : CodeAt image base code) (w : BitVec 32) (off : BitVec 21) (hw : code[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (hpc : base + BitVec.ofNat 64 (4 * idx) = pc) (htarget : pc + signExtend21 off = target)
    (hra : pc + 4#64 = ra) :
    ∀ s : MachineState, s.pc = pc → ∃ t, Steps image s 1 1 t ∧ t.pc = target ∧
      t.getReg .x1 = ra ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  intro s hs
  have hf : fetch image s = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch_at hcode idx w hw s (hs.trans hpc.symm), hdec]
  refine ⟨_, Steps.of_jal_ra hf, ?_, ?_, ?_, ?_⟩
  · show s.pc + signExtend21 off = target
    rw [hs, htarget]
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs, hra]
  · intro r hr
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h]))]
  · intro a; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

end ShrincsGolfCandidate.M167_2832.Machine.SVSignCode

/-! Closed certificates for the short entry blocks. Check their instruction counts and
    symbolic results before importing the full signing simulation. -/
namespace ShrincsGolfCandidate.M167_2832.Machine.SignProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.M167_2832.Machine.AutoLayout ShrincsGolfCandidate.M167_2832.Machine.Base

set_option Elab.async false
set_option maxRecDepth 3000

/-! Symbolic blocks for the entry, first draw, and two exits. -/

private theorem start_length : CODE_sg_start.length = 182 := rfl

private theorem start_fits {idx len : Nat} (bound : idx + len ≤ 182) : idx + len ≤ CODE_sg_start.length :=
  start_length.symm ▸ bound

private def sgSet0Blk : List (BitVec 32) := CODE_sg_start.take 2  -- `li a0, 0; j build_search`
private def sgSet1Blk : List (BitVec 32) := (CODE_sg_start.drop 2).take 9
private def sgSet2aBlk : List (BitVec 32) := (CODE_sg_start.drop 12).take 3
private def sgSet2bBlk : List (BitVec 32) := (CODE_sg_start.drop 15).take 3
private def sgSet3Blk : List (BitVec 32) := (CODE_sg_start.drop 19).take 7
private def sgSet4Blk : List (BitVec 32) := (CODE_sg_start.drop 27).take 4
private def sgSet5Blk : List (BitVec 32) := (CODE_sg_start.drop 33).take 20
private def sgSet6Blk : List (BitVec 32) := (CODE_sg_start.drop 54).take 11
private def sgFailBlk : List (BitVec 32) := (CODE_sg_start.drop 175).take 2
private def sgSuccBlk : List (BitVec 32) := (CODE_sg_start.drop 179).take 2

shrincs_block sgSet0Sym := symRun {} sgSet0Blk 0x1000#64 5
shrincs_block sgSet1Sym := symRun {} sgSet1Blk 0x1000#64 14
shrincs_block sgSet2aSym := symRun {} sgSet2aBlk 0x1000#64 6
shrincs_block sgSet2bSym := symRun {} sgSet2bBlk 0x1000#64 6
shrincs_block sgSet3Sym := symRun {} sgSet3Blk 0x1000#64 12
shrincs_block sgSet4Sym := symRun {} sgSet4Blk 0x1000#64 8
shrincs_block sgSet5Sym := symRun {} sgSet5Blk 0x1000#64 25
shrincs_block sgSet6Sym := symRun {} sgSet6Blk 0x1000#64 16
shrincs_block sgFailSym := symRun {} sgFailBlk 0x1000#64 6
shrincs_block sgSuccSym := symRun {} sgSuccBlk 0x1000#64 6

private theorem sgIndepSet0 : allPcIndep sgSet0Blk = true := rfl
private theorem sgIndepSet1 : allPcIndep sgSet1Blk = true := rfl
private theorem sgIndepSet2a : allPcIndep sgSet2aBlk = true := rfl
private theorem sgIndepSet2b : allPcIndep sgSet2bBlk = true := rfl
private theorem sgIndepSet3 : allPcIndep sgSet3Blk = true := rfl
private theorem sgIndepSet4 : allPcIndep sgSet4Blk = true := rfl
private theorem sgIndepSet5 : allPcIndep sgSet5Blk = true := rfl
private theorem sgIndepSet6 : allPcIndep sgSet6Blk = true := rfl
private theorem sgIndepFail : allPcIndep sgFailBlk = true := rfl
private theorem sgIndepSucc : allPcIndep sgSuccBlk = true := rfl

theorem sgPresSet0 : regFilePreserved [.x10] sgSet0Sym.res.st.regs = true := rfl
theorem sgPresSet1 : regFilePreserved [.x8, .x9, .x10, .x11, .x12, .x18, .x19] sgSet1Sym.res.st.regs = true := rfl
theorem sgPresSet2a : regFilePreserved [] sgSet2aSym.res.st.regs = true := rfl
theorem sgPresSet2b : regFilePreserved [.x10, .x11, .x12] sgSet2bSym.res.st.regs = true := rfl
theorem sgPresSet3 : regFilePreserved [.x10, .x11, .x12, .x13] sgSet3Sym.res.st.regs = true := rfl
theorem sgPresSet4 : regFilePreserved [.x10, .x11, .x12, .x13] sgSet4Sym.res.st.regs = true := rfl
theorem sgPresSet5 : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12] sgSet5Sym.res.st.regs = true := rfl
theorem sgPresSet6 : regFilePreserved [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] sgSet6Sym.res.st.regs = true := rfl

theorem sgMemSet0 : sgSet0Sym.res.st.mem = [] := rfl
theorem sgMemSet1  : sgSet1Sym.res.st.mem  = [] := rfl
theorem sgMemSet2b : sgSet2bSym.res.st.mem = [] := rfl
theorem sgMemSet4 : sgSet4Sym.res.st.mem = [] := rfl
theorem sgMemSet6 : sgSet6Sym.res.st.mem = [] := rfl
theorem sgMemSucc : sgSuccSym.res.st.mem = [] := rfl

abbrev entryPC (i : Nat) : Word := 0x1000#64 + BitVec.ofNat 64 (4 * i)

private theorem block_pc (res : Result) (s : MachineState) (i : Nat) (symPc dest : Word)
    (closed : res.pc = .c symPc) (reloc : symPc + (entryPC i - 0x1000#64) = dest) :
    (res.st.toState s (res.pc.eval s + (entryPC i - 0x1000#64))).pc = dest :=
  (SymState.toState_pc res.st s _).trans
    ((congrArg (fun e : E => e.eval s + (entryPC i - 0x1000#64)) closed).trans reloc)

theorem sgSet0_run {image : Image} (hc : CodeAt image 0x1000#64 CODE_sg_start)
    (s : MachineState) (pc : s.pc = 0x1000#64) :
    Steps image s 2 2
      (sgSet0Sym.res.st.toState s (sgSet0Sym.res.pc.eval s + (entryPC 0 - 0x1000#64))) :=
  Steps.of_eq (symRun_reloc sgSet0Sym sgIndepSet0 (CodeAt.sub hc 0 2 (start_fits (by decide)))
    s (pc.trans (by decide)) (by trivial)) rfl rfl

theorem sgSet0_pc (s : MachineState) :
    (sgSet0Sym.res.st.toState s (sgSet0Sym.res.pc.eval s + (entryPC 0 - 0x1000#64))).pc = 0x34b8#64 :=
  block_pc sgSet0Sym.res s 0 0x34b8#64 0x34b8#64 rfl (by decide)

theorem sgSet1_run {image : Image} (hc : CodeAt image 0x1000#64 CODE_sg_start)
    (s : MachineState) (pc : s.pc = 0x1008#64) :
    Steps image s 9 9
      (sgSet1Sym.res.st.toState s (sgSet1Sym.res.pc.eval s + (entryPC 2 - 0x1000#64))) :=
  Steps.of_eq (symRun_reloc sgSet1Sym sgIndepSet1 (CodeAt.sub hc 2 9 (start_fits (by decide)))
    s (pc.trans (by decide)) (by trivial)) rfl rfl

theorem sgSet1_pc (s : MachineState) :
    (sgSet1Sym.res.st.toState s (sgSet1Sym.res.pc.eval s + (entryPC 2 - 0x1000#64))).pc = 0x102c#64 :=
  block_pc sgSet1Sym.res s 2 0x1024#64 0x102c#64 rfl (by decide)

theorem sgSet2a_run {image : Image} (hc : CodeAt image 0x1000#64 CODE_sg_start)
    (s : MachineState) (pc : s.pc = 0x1030#64) (addr : s.getReg .x19 = 0x1380#64) :
    Steps image s 3 3
      (sgSet2aSym.res.st.toState s (sgSet2aSym.res.pc.eval s + (entryPC 12 - 0x1000#64))) :=
  Steps.of_eq (symRun_reloc sgSet2aSym sgIndepSet2a (CodeAt.sub hc 12 3 (start_fits (by decide)))
    s (pc.trans (by decide)) (by
      dsimp only [Result.obligs, Oblig.all, sgSet2aSym.res, Oblig.holds, Addr.eval, E.eval]
      rw [addr] <;> decide)) rfl rfl

theorem sgSet2a_pc (s : MachineState) :
    (sgSet2aSym.res.st.toState s (sgSet2aSym.res.pc.eval s + (entryPC 12 - 0x1000#64))).pc = 0x103c#64 :=
  block_pc sgSet2aSym.res s 12 0x100c#64 0x103c#64 rfl (by decide)

theorem sgSet2b_run {image : Image} (hc : CodeAt image 0x1000#64 CODE_sg_start)
    (s : MachineState) (pc : s.pc = 0x103c#64) (addr : s.getReg .x8 = 0x50000#64) :
    Steps image s 3 3
      (sgSet2bSym.res.st.toState s (sgSet2bSym.res.pc.eval s + (entryPC 15 - 0x1000#64))) :=
  Steps.of_eq (symRun_reloc sgSet2bSym sgIndepSet2b (CodeAt.sub hc 15 3 (start_fits (by decide)))
    s (pc.trans (by decide)) (by
      dsimp only [Result.obligs, Oblig.all, sgSet2bSym.res, Oblig.holds, Addr.eval, E.eval]
      rw [addr] <;> decide)) rfl rfl

theorem sgSet2b_pc (s : MachineState) :
    (sgSet2bSym.res.st.toState s (sgSet2bSym.res.pc.eval s + (entryPC 15 - 0x1000#64))).pc = 0x1048#64 :=
  block_pc sgSet2bSym.res s 15 0x100c#64 0x1048#64 rfl (by decide)

theorem sgSet3_run {image : Image} (hc : CodeAt image 0x1000#64 CODE_sg_start)
    (s : MachineState) (pc : s.pc = 0x104c#64) (addr : s.getReg .x19 = 0x1380#64) :
    Steps image s 7 7
      (sgSet3Sym.res.st.toState s (sgSet3Sym.res.pc.eval s + (entryPC 19 - 0x1000#64))) :=
  Steps.of_eq (symRun_reloc sgSet3Sym sgIndepSet3 (CodeAt.sub hc 19 7 (start_fits (by decide)))
    s (pc.trans (by decide)) (by
      dsimp only [Result.obligs, Oblig.all, sgSet3Sym.res, Oblig.holds, Addr.eval, E.eval]
      rw [addr] <;> decide)) rfl rfl

theorem sgSet3_pc (s : MachineState) :
    (sgSet3Sym.res.st.toState s (sgSet3Sym.res.pc.eval s + (entryPC 19 - 0x1000#64))).pc = 0x1068#64 :=
  block_pc sgSet3Sym.res s 19 0x101c#64 0x1068#64 rfl (by decide)

theorem sgSet4_run {image : Image} (hc : CodeAt image 0x1000#64 CODE_sg_start)
    (s : MachineState) (pc : s.pc = 0x106c#64) :
    Steps image s 4 4
      (sgSet4Sym.res.st.toState s (sgSet4Sym.res.pc.eval s + (entryPC 27 - 0x1000#64))) :=
  Steps.of_eq (symRun_reloc sgSet4Sym sgIndepSet4 (CodeAt.sub hc 27 4 (start_fits (by decide)))
    s (pc.trans (by decide)) (by trivial)) rfl rfl

theorem sgSet4_pc (s : MachineState) :
    (sgSet4Sym.res.st.toState s (sgSet4Sym.res.pc.eval s + (entryPC 27 - 0x1000#64))).pc = 0x107c#64 :=
  block_pc sgSet4Sym.res s 27 0x1010#64 0x107c#64 rfl (by decide)

theorem sgSet5_run {image : Image} (hc : CodeAt image 0x1000#64 CODE_sg_start)
    (s : MachineState) (pc : s.pc = 0x1084#64) :
    Steps image s 20 20
      (sgSet5Sym.res.st.toState s (sgSet5Sym.res.pc.eval s + (entryPC 33 - 0x1000#64))) :=
  Steps.of_eq (symRun_reloc sgSet5Sym sgIndepSet5 (CodeAt.sub hc 33 20 (start_fits (by decide)))
    s (pc.trans (by decide)) (by trivial)) rfl rfl

theorem sgSet5_pc (s : MachineState) :
    (sgSet5Sym.res.st.toState s (sgSet5Sym.res.pc.eval s + (entryPC 33 - 0x1000#64))).pc = 0x10d4#64 :=
  block_pc sgSet5Sym.res s 33 0x1050#64 0x10d4#64 rfl (by decide)

theorem sgSet6_run {image : Image} (hc : CodeAt image 0x1000#64 CODE_sg_start)
    (s : MachineState) (pc : s.pc = 0x10d8#64) (addr : s.getReg .x12 = 0x1040#64) :
    Steps image s 11 11
      (sgSet6Sym.res.st.toState s (sgSet6Sym.res.pc.eval s + (entryPC 54 - 0x1000#64))) :=
  Steps.of_eq (symRun_reloc sgSet6Sym sgIndepSet6 (CodeAt.sub hc 54 11 (start_fits (by decide)))
    s (pc.trans (by decide)) (by
      dsimp only [Result.obligs, Oblig.all, sgSet6Sym.res, Oblig.holds, Addr.eval, E.eval]
      rw [addr] <;> decide)) rfl rfl

theorem sgSet6_pc (s : MachineState) :
    (sgSet6Sym.res.st.toState s (sgSet6Sym.res.pc.eval s + (entryPC 54 - 0x1000#64))).pc = 0x1104#64 :=
  block_pc sgSet6Sym.res s 54 0x102c#64 0x1104#64 rfl (by decide)

theorem sgFail_run {image : Image} (hc : CodeAt image 0x1000#64 CODE_sg_start)
    (s : MachineState) (pc : s.pc = 0x12bc#64) :
    Steps image s 2 2
      (sgFailSym.res.st.toState s (sgFailSym.res.pc.eval s + (entryPC 175 - 0x1000#64))) :=
  Steps.of_eq (symRun_reloc sgFailSym sgIndepFail (CodeAt.sub hc 175 2 (start_fits (by decide)))
    s (pc.trans (by decide)) (by trivial)) rfl rfl

theorem sgFail_pc (s : MachineState) :
    (sgFailSym.res.st.toState s (sgFailSym.res.pc.eval s + (entryPC 175 - 0x1000#64))).pc = 0x12c4#64 :=
  block_pc sgFailSym.res s 175 0x1008#64 0x12c4#64 rfl (by decide)

theorem sgSucc_run {image : Image} (hc : CodeAt image 0x1000#64 CODE_sg_start)
    (s : MachineState) (pc : s.pc = 0x12cc#64) :
    Steps image s 2 2
      (sgSuccSym.res.st.toState s (sgSuccSym.res.pc.eval s + (entryPC 179 - 0x1000#64))) :=
  Steps.of_eq (symRun_reloc sgSuccSym sgIndepSucc (CodeAt.sub hc 179 2 (start_fits (by decide)))
    s (pc.trans (by decide)) (by trivial)) rfl rfl

theorem sgSucc_pc (s : MachineState) :
    (sgSuccSym.res.st.toState s (sgSuccSym.res.pc.eval s + (entryPC 179 - 0x1000#64))).pc = 0x12d4#64 :=
  block_pc sgSuccSym.res s 179 0x1008#64 0x12d4#64 rfl (by decide)

end ShrincsGolfCandidate.M167_2832.Machine.SignProof
