import ShrincsGolfCandidate.Enum15.Full.Gate16.TargetSearch
import ShrincsGolfCandidate.Enum15.Full.Gate16.GateRank
namespace ShrincsGolfCandidate.Enum15.Full.Gate16
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv
open ShrincsGolfCandidate.Enum15.Search
set_option maxRecDepth 8192

structure SuffixIn (s : MachineState) (late : Bool) (m a n rank : Nat) : Prop where
  pc : s.pc=0x275c#64
  pair : s.getReg .x29=ix (pairBase late m)
  allowance : s.getReg .x12=ix a
  stride : s.getReg .x17=ix (capOf late+1)
  sum : s.getReg .x15=ix n
  radix : s.getReg .x16=ix (baseOf late)
  cut : s.getReg .x6=ix (baseOf late-3)
  remaining : wide (s.getReg .x31) (s.getReg .x10)=rank

structure Dispatch (t : MachineState) (row : Word) (p : Nat → Nat) (l n rank : Nat) : Prop where
  pc : t.pc=(if rank < p n-leftAt p l then 0x2818#64 else 0x27d4#64)
  base : t.getReg .x19=row
  low : t.getReg .x20=ix l
  sum : t.getReg .x15=ix n
  remaining : wide (t.getReg .x31) (t.getReg .x10)=rank
  top : wide (t.getReg .x22) (t.getReg .x21)=p n
  mass : wide (t.getReg .x25) (t.getReg .x24)=p n-leftAt p l

theorem suffix_dispatch (d : List Byte) (s : MachineState) (late : Bool) (m a n rank : Nat) (p : Nat → Nat)
    (input : SuffixIn s late m a n rank) (al : a≤1) (sum : n≤capOf late)
    (mem : readsRow s.mem (ix (rowBase late m a)) (capOf late) p) (mono : ∀ i j,i≤j → p i≤p j) :
    ∃ t k, Steps (verifyImage d) s k k t ∧ k≤28 ∧ t.mem=s.mem ∧
      Dispatch t (ix (rowBase late m a)) p (loOf (baseOf late) n) n rank := by
  let l := loOf (baseOf late) n
  let row := ix (rowBase late m a)
  have lc : l≤n := by unfold l loOf;omega
  have cap : capOf late≤524 := by cases late <;> decide
  let st := chooseRowEnd s
  obtain ⟨se,sp,sr,sl,_,sm⟩ := choose_suffix_row d s late m a n input.pc input.pair input.allowance
    input.stride al sum input.sum input.radix input.cut
  have mt : readsRow st.mem row (capOf late) p := by change readsRow (chooseRowEnd s).mem _ _ _;rw [sm];exact mem
  obtain ⟨b,j,left,jj,bpc,bval,bmem,br,bl,bs,blo,bhi⟩ :=
    left_prefix_read d st row p (capOf late) l sp sr sl mt (by omega) cap
  have le : leftAt p l≤p n := by
    cases hl : l with
    | zero => exact Nat.zero_le _
    | succ i => rw [hl] at lc;exact mono i n (by omega)
  have bm : readsRow b.mem row (capOf late) p := by rw [bmem];exact mt
  let v := massEnd b
  obtain ⟨mstep,vpc,vframe,vt,vmass⟩ := mass_read d b row p (capOf late) n (leftAt p l)
    bpc (br.trans sr) (bs.trans input.sum) bm sum cap bval le
  obtain ⟨vm,vr,vl,vs,vlo,vhi⟩ := vframe
  have rk : wide (v.getReg .x31) (v.getReg .x10)=rank := by
    change wide ((massEnd b).getReg .x31) ((massEnd b).getReg .x10)=rank
    rw [vhi,vlo,bhi,blo];exact input.remaining
  obtain ⟨t,gate,tpc,tm,reg⟩ := rank_branch d v vpc
  refine ⟨t,11+j+8+3,join_steps (join_steps (join_steps se left) mstep) gate,by omega,tm.trans (vm.trans (bmem.trans sm)),?_⟩
  refine ⟨?_,(reg .x19 (by decide)).trans (vr.trans (br.trans sr)),(reg .x20 (by decide)).trans (vl.trans (bl.trans sl)),
    (reg .x15 (by decide)).trans (vs.trans (bs.trans input.sum)),?_,?_,?_⟩
  · rw [tpc,ordinaryPC,rk];change (if rank<wide ((massEnd b).getReg .x25) ((massEnd b).getReg .x24) then _ else _) = _
    rw [vmass]
  · rw [reg .x31 (by decide),reg .x10 (by decide)];exact rk
  · rw [reg .x22 (by decide),reg .x21 (by decide)];exact vt
  · rw [reg .x25 (by decide),reg .x24 (by decide)];exact vmass

/-- Actual suffix entry through ordinary digit selection, including zero residual sum. -/
theorem ordinary_caller_index (d : List Byte) (s : MachineState) (late : Bool) (m a n rank : Nat) (p : Nat → Nat)
    (input : SuffixIn s late m a n rank) (al : a≤1) (sum : n≤capOf late)
    (mem : readsRow s.mem (ix (rowBase late m a)) (capOf late) p) (mono : ∀ i j,i≤j → p i≤p j)
    (isOrdinary : rank<p n-leftAt p (loOf (baseOf late) n)) :
    let l := loOf (baseOf late) n
    let ans := lower p (p n-1-rank) 6 l n
    ∃ t k, Steps (verifyImage d) s k k t ∧ k≤145 ∧ t.pc=0x270c#64 ∧
      t.getReg .x20=ix ans.1 ∧ t.mem=s.mem := by
  obtain ⟨v,j,path,jj,vm,st⟩ := suffix_dispatch d s late m a n rank p input al sum mem mono
  have sp := st.pc;rw [if_pos isOrdinary] at sp
  have mv : readsRow v.mem (ix (rowBase late m a)) (capOf late) p := by rw [vm];exact mem
  have span : n-loOf (baseOf late) n<64 := by cases late <;> simp only [baseOf,loOf,Bool.false_eq_true,if_false,if_true] <;> omega
  obtain ⟨t,k,part,kk,exit,out,tm⟩ := search_from_caller d v _ p (capOf late) _ n rank sp st.base st.low st.sum
    st.top st.remaining (by omega) mv (by cases late <;> decide) (by unfold loOf;omega) sum span mono
  exact ⟨t,j+k,join_steps path part,by omega,exit,out,tm.trans vm⟩

end ShrincsGolfCandidate.Enum15.Full.Gate16
