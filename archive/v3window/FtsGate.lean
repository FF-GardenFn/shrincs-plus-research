import ShrincsGolfCandidate.V3Window.FtsGatePath0
import ShrincsGolfCandidate.V3Window.FtsGatePath1
import ShrincsGolfCandidate.V3Window.FtsGatePath2
import ShrincsGolfCandidate.V3Window.FtsGatePath3
import ShrincsGolfCandidate.V3Window.FtsGatePath4

namespace ShrincsGolfCandidate.V3Window
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

instance (s : MachineState) : Decidable (ftsFieldsOK s) := by unfold ftsFieldsOK; infer_instance

def ftsGateCost (s : MachineState) : Nat :=
  if fField0 s<152000 then
    if fField1 s<384 then
      if fField2 s<7640^4 then
        if fField3 s<7640^3*3150 then 16 else 15
      else 11
    else 7
  else 4

/-- From the first instruction after HASH to the retry or restore block. No assumption
on the 256 returned bits. The request memory, response memory and retry registers
are preserved, and the total here is ordinary instructions only (HASH is before entry). -/
theorem fts_gate (s : MachineState) (pos : s.pc=9632#64) (cfg : FtsConstants s) :
    ∃ t, Steps verify s (ftsGateCost s) (ftsGateCost s) t ∧
      t.pc=(if ftsFieldsOK s then 9720#64 else 9696#64) ∧
      (∀ a, t.getMem a=s.getMem a) ∧ t.getReg .x10=s.getReg .x10 ∧
      t.getReg .x12=s.getReg .x12 ∧ t.getReg .x13=s.getReg .x13 ∧ t.getReg .x14=s.getReg .x14 := by
  by_cases a : fField0 s<152000
  · by_cases b : fField1 s<384
    · by_cases c : fField2 s<7640^4
      · by_cases d : fField3 s<7640^3*3150
        · simp only [ftsGateCost,ftsFieldsOK,a,b,c,d,if_true,and_self]
          exact ⟨_,fgPath4 s pos cfg a b c d,rfl,fun _=>rfl,rfl,rfl,rfl,rfl⟩
        · simp only [ftsGateCost,ftsFieldsOK,a,b,c,d,if_true,if_false,true_and]
          exact ⟨_,fgPath3 s pos cfg a b c d,rfl,fun _=>rfl,rfl,rfl,rfl,rfl⟩
      · simp only [ftsGateCost,ftsFieldsOK,a,b,c,if_true,if_false,true_and,false_and]
        exact ⟨_,fgPath2 s pos cfg a b c,rfl,fun _=>rfl,rfl,rfl,rfl,rfl⟩
    · simp only [ftsGateCost,ftsFieldsOK,a,b,if_true,if_false,true_and,false_and]
      exact ⟨_,fgPath1 s pos cfg a b,rfl,fun _=>rfl,rfl,rfl,rfl,rfl⟩
  · simp only [ftsGateCost,ftsFieldsOK,a,if_false,false_and]
    exact ⟨_,fgPath0 s pos cfg a,rfl,fun _=>rfl,rfl,rfl,rfl,rfl⟩

end ShrincsGolfCandidate.V3Window
