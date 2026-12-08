import ShrincsGolfCandidate.Enum15.Full.CarryFetch
import ShrincsGolfCandidate.Enum15.Full.Steps
import Init.Data.BitVec.Lemmas
import Init.Omega

namespace ShrincsGolfCandidate.Enum15.Full
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv
set_option maxRecDepth 8192

def takeCarry (u : Word) : Word := (u <<< 7) >>> 49
def mergeCarry (lo hi c : Word) : Word := (lo ||| (hi <<< 57)) ||| (c <<< 42)

theorem takeCarry_field (u : Word) : takeCarry u = (u.extractLsb' 42 15).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeCarry, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  by_cases h : i < 15
  · simp [h, hi, show 49+i<64 by omega, show ¬49+i<7 by omega, show 49+i-7=42+i by omega]
  · simp [h, hi, show ¬49+i<64 by omega]

theorem mergeCarry_fields (lo : BitVec 42) (hi : BitVec 7) (c : BitVec 15) :
    mergeCarry (lo.setWidth 64) (hi.setWidth 64) (c.setWidth 64) = hi ++ (c ++ lo) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  simp only [mergeCarry, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append]
  by_cases hl : i < 42
  · simp [h, hl, show i < 57 by omega]
  · by_cases hm : i < 57
    · simp [h, hl, hm, show i-42 < 64 by omega, BitVec.getLsbD_of_ge lo i (by omega)]
    · simp [h, hl, hm, show i-57 < 64 by omega, show i-42 < 64 by omega,
        BitVec.getLsbD_of_ge lo i (by omega), BitVec.getLsbD_of_ge c (i-42) (by omega)]

def s1 (s : MachineState) := (s.setReg .x22 (s.getReg .x15 <<< 7)).setPC 0x13a4#64
def s2 (s : MachineState) := ((s1 s).setReg .x22 (takeCarry (s.getReg .x15))).setPC 0x13a8#64
def sOut (s : MachineState) := (s2 s).setPC 0x13c0#64

theorem signer_extracts_fragment (data : List Byte) (s : MachineState) (pc : s.pc=0x13a0#64) :
    Steps (signImage data) s 3 3 (sOut s) ∧
    (sOut s).getReg .x22 = ((s.getReg .x15).extractLsb' 42 15).setWidth 64 ∧
    (sOut s).pc = 0x13c0#64 ∧ (∀ a, (sOut s).getMem a = s.getMem a) := by
  refine ⟨?_,takeCarry_field _,rfl,fun _ => rfl⟩
  have one : ordinaryStep s (.base (.SLLI .x22 .x15 7#6)) = some (s1 s) := by
    change some ((s.setReg .x22 (s.getReg .x15 <<< 7)).setPC (s.pc+4)) = _
    rw [pc];rfl
  refine Steps.step (fetchSign0 data s pc) one (k:=2) (c:=2) ?_
  refine Steps.step (fetchSign1 data (s1 s) rfl) (by rfl) (k:=1) (c:=1) ?_
  exact Steps.step (fetchSign2 data (s2 s) rfl) (by rfl) (Steps.refl _)

def v1 (s : MachineState) := (s.setReg .x28 (s.getReg .x16 <<< 57)).setPC 0x14dc#64
def v2 (s : MachineState) := ((v1 s).setReg .x29 (s.getReg .x30 <<< 42)).setPC 0x14e0#64
def v3 (s : MachineState) := ((v2 s).setReg .x15 (s.getReg .x15 ||| (s.getReg .x16 <<< 57))).setPC 0x14e4#64
def v4 (s : MachineState) := ((v3 s).setReg .x15 (mergeCarry (s.getReg .x15) (s.getReg .x16) (s.getReg .x30))).setPC 0x14e8#64
def v5 (s : MachineState) := ((v4 s).setReg .x16 0#64).setPC 0x14ec#64
def vOut (s : MachineState) := (v5 s).setPC 0x1508#64

theorem verifier_fragment_steps (data : List Byte) (s : MachineState) (pc : s.pc=0x14d8#64) :
    Steps (verifyImage data) s 6 6 (vOut s) ∧
    (vOut s).getReg .x15 = mergeCarry (s.getReg .x15) (s.getReg .x16) (s.getReg .x30) ∧
    (vOut s).getReg .x14 = s.getReg .x14 ∧ (vOut s).getReg .x16 = 0#64 ∧
    (vOut s).pc = 0x1508#64 ∧ (∀ a, (vOut s).getMem a = s.getMem a) := by
  refine ⟨?_,rfl,rfl,rfl,rfl,fun _ => rfl⟩
  have one : ordinaryStep s (.base (.SLLI .x28 .x16 57#6))=some (v1 s) := by
    change some ((s.setReg .x28 (s.getReg .x16 <<< 57)).setPC (s.pc+4)) = _
    rw [pc];rfl
  refine Steps.step (fetchVerify0 data s pc) one (k:=5) (c:=5) ?_
  refine Steps.step (fetchVerify1 data (v1 s) rfl) (by rfl) (k:=4) (c:=4) ?_
  refine Steps.step (fetchVerify2 data (v2 s) rfl) (by rfl) (k:=3) (c:=3) ?_
  refine Steps.step (fetchVerify3 data (v3 s) rfl) (by rfl) (k:=2) (c:=2) ?_
  refine Steps.step (fetchVerify4 data (v4 s) rfl) (by rfl) (k:=1) (c:=1) ?_
  exact Steps.step (fetchVerify5 data (v5 s) rfl) (by rfl) (Steps.refl _)

theorem verifier_restores_sibling (data : List Byte) (s : MachineState) (pc : s.pc=0x14d8#64)
    (lo : BitVec 42) (hi : BitVec 7) (c : BitVec 15)
    (hl : s.getReg .x15=lo.setWidth 64) (hh : s.getReg .x16=hi.setWidth 64)
    (hc : s.getReg .x30=c.setWidth 64) :
    Steps (verifyImage data) s 6 6 (vOut s) ∧
    ((vOut s).getReg .x15 ++ (vOut s).getReg .x14) = ((hi ++ (c ++ lo)) ++ s.getReg .x14) := by
  obtain ⟨st,hu,hlow,_⟩ := verifier_fragment_steps data s pc
  exact ⟨st,by rw [hu,hl,hh,hc,mergeCarry_fields,hlow]⟩

end ShrincsGolfCandidate.Enum15.Full
