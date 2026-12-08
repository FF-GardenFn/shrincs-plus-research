import ShrincsGolfCandidate.Enum15.Full.Gate16.RowSetup
import ShrincsGolfCandidate.Enum15.Full.Gate16.PathzeroLeft
import ShrincsGolfCandidate.Enum15.Full.Gate16.PathloadLeft
import ShrincsGolfCandidate.Enum15.Full.Gate16.Pathmass
namespace ShrincsGolfCandidate.Enum15.Full.Gate16
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv
set_option maxRecDepth 8192

def leftAt (p : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => p i

def activeFrame (s t : MachineState) : Prop :=
  t.mem=s.mem ∧ t.getReg .x19=s.getReg .x19 ∧ t.getReg .x20=s.getReg .x20 ∧
  t.getReg .x15=s.getReg .x15 ∧ t.getReg .x10=s.getReg .x10 ∧ t.getReg .x31=s.getReg .x31

theorem previous_addresses (row : Word) (k : Nat) :
    (row+ix (16*(k+1)))+signExtend12 4080#12=row+ix (16*k) ∧
    (row+ix (16*(k+1)))+signExtend12 4088#12=(row+ix (16*k))+8 := by
  have add : ix (16*(k+1))=ix (16*k)+ix 16 := by rw [Nat.mul_succ];exact BitVec.ofNat_add _ _
  rw [add]
  simp only [BitVec.add_assoc,show ix 16 + signExtend12 4080#12=0#64 by decide,
    show ix 16+ signExtend12 4088#12=8#64 by decide,BitVec.add_zero,true_and] <;> rfl

theorem left_prefix_read (d : List Byte) (s : MachineState) (row : Word) (p : Nat → Nat) (cap l : Nat)
    (pc : s.pc=0x2788#64) (base : s.getReg .x19=row) (low : s.getReg .x20=ix l)
    (mem : readsRow s.mem row cap p) (lc : l≤cap) (bound : cap≤524) :
    ∃ t k, Steps (verifyImage d) s k k t ∧ k≤6 ∧ t.pc=0x27a8#64 ∧
      wide (t.getReg .x25) (t.getReg .x24)=leftAt p l ∧ activeFrame s t := by
  cases l with
  | zero =>
    have test : zeroLeft2788Guard s=true := by unfold zeroLeft2788Guard;rw [low];rfl
    refine ⟨zeroLeftEnd s,3,zeroLeft_steps d s pc test,by decide,rfl,?_,?_⟩
    · rw [zeroLeft_reg,zeroLeft_reg];change wide 0#64 0#64=0;decide +kernel
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | succ i =>
    have test : loadLeft2788Guard s=false := by
      unfold loadLeft2788Guard;rw [low]
      have non : ix (i+1)≠0#64 := by
        intro e;have h := congrArg BitVec.toNat e
        change (i+1)%18446744073709551616=0 at h; rw [Nat.mod_eq_of_lt (by omega)] at h;omega
      simp [non]
    obtain ⟨hi,lo,vh,vl,mh,ml,val⟩ := mem i (by omega)
    have ap : loadLeft2790V s=row+ix (16*(i+1)) := by
      unfold loadLeft2790V loadLeft278cV;rw [base,low,stride16 _ (by omega)]
    obtain ⟨al,ah⟩ := previous_addresses row i
    have loaddr : loadLeft2794Addr s=row+ix (16*i) := by unfold loadLeft2794Addr;rw [ap];exact al
    have hiaddr : loadLeft2798Addr s=(row+ix (16*i))+8 := by unfold loadLeft2798Addr;rw [ap];exact ah
    have lval : loadLeft2794V s=lo := by change s.mem (loadLeft2794Addr s)=lo;rw [loaddr];exact ml
    have hval : loadLeft2798V s=hi := by change s.mem (loadLeft2798Addr s)=hi;rw [hiaddr];exact mh
    refine ⟨loadLeftEnd s,6,loadLeft_steps d s pc test (by rw [loaddr];exact vl) (by rw [hiaddr];exact vh),by decide,rfl,?_,?_⟩
    · change wide (loadLeft2798V s) (loadLeft2794V s)=p i
      rw [hval,lval];exact val
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem mass_read (d : List Byte) (s : MachineState) (row : Word) (p : Nat → Nat) (cap n L : Nat)
    (pc : s.pc=0x27a8#64) (base : s.getReg .x19=row) (sum : s.getReg .x15=ix n)
    (mem : readsRow s.mem row cap p) (size : n≤cap) (bound : cap≤524)
    (left : wide (s.getReg .x25) (s.getReg .x24)=L) (ord : L≤p n) :
    let t := massEnd s
    Steps (verifyImage d) s 8 8 t ∧ t.pc=0x27c8#64 ∧ activeFrame s t ∧
      wide (t.getReg .x22) (t.getReg .x21)=p n ∧
      wide (t.getReg .x25) (t.getReg .x24)=p n-L := by
  obtain ⟨hi,lo,vh,vl,mh,ml,val⟩ := mem n size
  have addr : mass27acV s=row+ix (16*n) := by
    unfold mass27acV mass27a8V;rw [base,sum,stride16 _ (by omega)]
  have al : mass27b0Addr s=row+ix (16*n) := by unfold mass27b0Addr;rw [addr];exact BitVec.add_zero _
  have ah : mass27b4Addr s=(row+ix (16*n))+8 := by unfold mass27b4Addr;rw [addr];rfl
  have lval : mass27b0V s=lo := by change s.mem (mass27b0Addr s)=lo;rw [al];exact ml
  have hval : mass27b4V s=hi := by change s.mem (mass27b4Addr s)=hi;rw [ah];exact mh
  refine ⟨mass_steps d s pc (by rw [al];exact vl) (by rw [ah];exact vh),rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,?_⟩
  · change wide (mass27b4V s) (mass27b0V s)=p n;rw [hval,lval];exact val
  · change wide (minusHi (mass27b4V s) (mass27b0V s) (s.getReg .x25) (s.getReg .x24))
        (mass27b0V s-s.getReg .x24)=p n-L
    rw [hval,lval,minus_wide _ _ _ _ (by rw [left,val];exact ord),val,left]
end ShrincsGolfCandidate.Enum15.Full.Gate16
