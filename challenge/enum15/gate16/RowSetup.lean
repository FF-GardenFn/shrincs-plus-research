import ShrincsGolfCandidate.Enum15.Full.Gate16.PathchooseRow
namespace ShrincsGolfCandidate.Enum15.Full.Gate16
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv
set_option maxRecDepth 8192

def capOf (late : Bool) : Nat := if late then 402 else 524
def baseOf (late : Bool) : Nat := if late then 43 else 65
def lenOf (late : Bool) : Nat := if late then 22 else 20
def pairBase (late : Bool) (m : Nat) : Nat :=
  (if late then 16482768 else 16146768) + 32*(capOf late+1)*m
def rowBase (late : Bool) (m a : Nat) : Nat := pairBase late m+16*((capOf late+1)*a)
def loOf (w sum : Nat) := sum-(w-3)

theorem unsext32 (x : BitVec 32) : (x.signExtend 64).truncate 32=x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((x.signExtend 64).setWidth 32).getLsbD i=x.getLsbD i
  rw [BitVec.getLsbD_setWidth,BitVec.getLsbD_signExtend];simp only [hi,show i<64 by omega,decide_true,Bool.true_and,if_true]

theorem ix_slt (l h : Nat) (a : l≤525) (b : h≤525) : (ix l).slt (ix h) ↔ l<h := by
  rw [BitVec.slt_iff_toInt_lt,ix_int l a,ix_int h b];omega

theorem ix_scale16 (n : Nat) (hn : n≤525) : ix n <<< (4:Nat)=ix (16*n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [ix,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show n<2^64 by omega)]
  rw [Nat.mul_comm n] <;> rfl

theorem plusThree (n w : Nat) (sum : n≤524) (wlo : 3≤w) (whi : w≤65) (active : w-3<n) :
    ((((ix n).truncate 32-(ix w).truncate 32).signExtend 64).truncate 32 + 3#32).signExtend 64 =
      ix (loOf w n) := by
  rw [unsext32,narrow_ix,narrow_ix]
  have add : (ix32 n - ix32 w)+3#32=ix32 (loOf w n) := by
    apply BitVec.eq_of_toNat_eq
    simp only [ix32,BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show n<2^32 by omega),Nat.mod_eq_of_lt (show w<2^32 by omega)]
    unfold loOf;change ((2^32-w+n)%2^32+3)%2^32=(n-(w-3))%2^32;omega
  rw [add,sext_ix _ (by unfold loOf;omega)]

theorem selected_lower (s : MachineState) (w n : Nat)
    (ss : s.getReg .x15=ix n) (ww : s.getReg .x16=ix w) (wc : s.getReg .x6=ix (w-3))
    (sum : n≤524) (wlo : 3≤w) (whi : w≤65) :
    (chooseRowEnd s).getReg .x20 = ix (loOf w n) := by
  rw [chooseRow_reg]
  change (0#64-chooseRow2760V s) &&& chooseRow2770V s = _
  have test := ix_slt (w-3) n (by omega) (by omega)
  by_cases active : w-3<n
  · have cmp := test.mpr active
    have yes : chooseRow2760V s=1#64 := by unfold chooseRow2760V;rw [wc,ss,if_pos cmp]
    rw [yes,show (0#64-1#64)=BitVec.allOnes 64 by decide,BitVec.allOnes_and]
    unfold chooseRow2770V chooseRow2768V
    rw [ss,ww]
    exact plusThree n w sum wlo whi active
  · have cmp : ¬(ix (w-3)).slt (ix n) := fun h => active (test.mp h)
    have no : chooseRow2760V s=0#64 := by unfold chooseRow2760V;rw [wc,ss,if_neg cmp]
    rw [no,BitVec.sub_zero,BitVec.zero_and]
    rw [show loOf w n=0 by unfold loOf;omega] <;> rfl

theorem selected_row (s : MachineState) (late : Bool) (m a : Nat)
    (bp : s.getReg .x29=ix (pairBase late m)) (allow : s.getReg .x12=ix a)
    (stride : s.getReg .x17=ix (capOf late+1)) (ha : a≤1) :
    (chooseRowEnd s).getReg .x19=ix (rowBase late m a) := by
  rw [chooseRow_reg];change s.getReg .x29+(chooseRow276cV s <<< (4:Nat))=_
  rw [bp];unfold chooseRow276cV chooseRow2764V chooseRow275cV;rw [allow,stride]
  have a01 : a=0 ∨ a=1 := by omega
  rcases a01 with z|one
  · subst a
    have mask : flagLT (ix 0) (signExtend12 1#12)+signExtend12 4095#12=0#64 := by decide +kernel
    rw [mask,BitVec.zero_and,show 0#64 <<< (4:Nat)=0#64 by decide,BitVec.add_zero]
    simp only [rowBase,Nat.mul_zero,Nat.add_zero]
  · subst a
    have mask : flagLT (ix 1) (signExtend12 1#12)+signExtend12 4095#12=BitVec.allOnes 64 := by decide +kernel
    rw [mask,BitVec.allOnes_and,ix_scale16 _ (by cases late <;> decide),BitVec.ofNat_add_ofNat]
    simp only [rowBase,Nat.mul_one]

/-- The first eleven words of the suffix body bind the selected row and the initial lower index. -/
theorem choose_suffix_row (d : List Byte) (s : MachineState) (late : Bool) (m a n : Nat)
    (pc : s.pc=0x275c#64) (bp : s.getReg .x29=ix (pairBase late m)) (allow : s.getReg .x12=ix a)
    (stride : s.getReg .x17=ix (capOf late+1)) (ha : a≤1) (sum : n≤capOf late)
    (ss : s.getReg .x15=ix n) (ww : s.getReg .x16=ix (baseOf late)) (wc : s.getReg .x6=ix (baseOf late-3)) :
    let t := chooseRowEnd s
    Steps (verifyImage d) s 11 11 t ∧ t.pc=0x2788#64 ∧ t.getReg .x19=ix (rowBase late m a) ∧
      t.getReg .x20=ix (loOf (baseOf late) n) ∧ t.getReg .x18=s.getReg .x19 ∧ t.mem=s.mem := by
  refine ⟨chooseRow_steps d s pc,rfl,selected_row s late m a bp allow stride ha,?_,?_,rfl⟩
  · apply selected_lower s _ _ ss ww wc <;> cases late <;> simp_all [baseOf,capOf] <;> omega
  · change s.getReg .x19+0#64=_;exact BitVec.add_zero _

theorem row_inside_image (late : Bool) (m a i : Nat)
    (ms : m<lenOf late) (al : a≤1) (hi : i≤capOf late) :
    16146768 ≤ rowBase late m a+16*i ∧ rowBase late m a+16*i+16 ≤ 16146768+619712 ∧
      (rowBase late m a+16*i)%16=0 := by
  cases late <;> simp_all [rowBase,pairBase,lenOf,capOf] <;> omega

end ShrincsGolfCandidate.Enum15.Full.Gate16
