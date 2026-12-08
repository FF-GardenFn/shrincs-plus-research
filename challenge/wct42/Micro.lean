import ShrincsGolfCandidate.Wct5.Machine.Rv

namespace ShrincsGolfCandidate.CounterRank.Micro
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.Wct5.Machine.Rv

inductive Op
  | lui (d : Reg) (i : BitVec 20)
  | addi (d a : Reg) (i : BitVec 12)
  | andi (d a : Reg) (i : BitVec 12)
  | shl (d a : Reg) (i : BitVec 6)
  | shr (d a : Reg) (i : BitVec 6)
  | plus (d a b : Reg) | bor (d a b : Reg) | mul (d a b : Reg)
  | divu (d a b : Reg) | remu (d a b : Reg)
  | load (d a : Reg) (off : BitVec 12) | store (a b : Reg) (off : BitVec 12)
  | guard (a b : Reg) (off : BitVec 13) | jump (off : BitVec 21) | halt

def Op.instr : Op → Instr
  | .lui d i => .LUI d i
  | .addi d a i => .ADDI d a i
  | .andi d a i => .ANDI d a i
  | .shl d a i => .SLLI d a i
  | .shr d a i => .SRLI d a i
  | .plus d a b => .ADD d a b
  | .bor d a b => .OR d a b
  | .mul d a b => .MUL d a b
  | .divu d a b => .DIVU d a b
  | .remu d a b => .REMU d a b
  | .load d a i => .LBU d a i
  | .store a b i => .SB a b i
  | .guard a b i => .BGEU a b i
  | .jump i => .JAL .x0 i
  | .halt => .ECALL

def Op.price : Op → Nat
  | .mul .. | .divu .. | .remu .. => 4
  | _ => 1

/-- Formula for a single decoded ordinary instruction. HASH is never used by either adapter.
The terminal ECALL is observed separately with the HALT ABI. -/
def Op.effect (o : Op) (s : MachineState) : Option MachineState :=
  let set := fun (d : Reg) (v : Word) => some ((s.setReg d v).setPC (s.pc+4))
  let r := s.getReg
  match o with
  | .lui d i => set d (((i.zeroExtend 32) <<< 12).signExtend 64)
  | .addi d a i => set d (r a+signExtend12 i)
  | .andi d a i => set d (r a &&& signExtend12 i)
  | .shl d a i => set d (r a <<< i.toNat)
  | .shr d a i => set d (r a >>> i.toNat)
  | .plus d a b => set d (r a+r b)
  | .bor d a b => set d (r a ||| r b)
  | .mul d a b => set d (r a*r b)
  | .divu d a b => set d (if r b==0#64 then BitVec.allOnes 64 else r a/r b)
  | .remu d a b => set d (if r b==0#64 then r a else r a%r b)
  | .load d a off =>
      let k := r a+signExtend12 off
      if accessValid k 1 then set d ((s.getByte k).zeroExtend 64) else none
  | .store a b off =>
      let k := r a+signExtend12 off
      if accessValid k 1 then some ((s.setByte k ((r b).truncate 8)).setPC (s.pc+4)) else none
  | .guard a b off => some (if ¬ BitVec.ult (r a) (r b) then s.setPC (s.pc+signExtend13 off) else s.setPC (s.pc+4))
  | .jump off => some (s.setPC (s.pc+signExtend21 off))
  | .halt => none

theorem real_effect (o : Op) (s : MachineState) : ordinaryStep s (.base o.instr)=o.effect s := by
  cases o <;> rfl
theorem real_price (o : Op) : instructionCycles (.base o.instr)=o.price := by cases o <;> rfl

structure Row where
  pc : Word
  op : Op

def Row.Valid (im : Image) (r : Row) :=
  (4096≤r.pc.toNat ∧ r.pc.toNat%4=0) ∧
  (im.code[(r.pc.toNat-4096)/4]?).bind decodeInstruction=some (.base r.op.instr)

theorem real_fetch {im : Image} {r : Row} (h : r.Valid im) {s : MachineState} (pc : s.pc=r.pc) :
    fetch im s=some (.base r.op.instr) := by
  unfold fetch
  rw [pc,if_pos h.1]
  have hv := h.2
  cases hi : im.code[(r.pc.toNat-4096)/4]? <;> rw [hi] at hv <;> exact hv

inductive Certified (im : Image) : List Row → Prop
  | nil : Certified im []
  | cons {r : Row} {rs : List Row} : r.Valid im → Certified im rs → Certified im (r::rs)

/-- Stream a consecutive code segment once, rather than indexing the entire program at each row. -/
inductive Matches : Nat → List Row → List (BitVec 32) → Prop
  | nil {i : Nat} : Matches i [] []
  | cons {i : Nat} {r : Row} {rs : List Row} {w : BitVec 32} {ws : List (BitVec 32)}
      (aligned : 4096≤r.pc.toNat ∧ r.pc.toNat%4=0)
      (idx : (r.pc.toNat-4096)/4=i) (decoded : decodeInstruction w=some (.base r.op.instr))
      (rest : Matches (i+1) rs ws) : Matches i (r::rs) (w::ws)

theorem cert_segment {im : Image} {i : Nat} {rs : List Row} {ws more : List (BitVec 32)}
    (m : Matches i rs ws) (h : im.code.drop i=ws++more) : Certified im rs := by
  induction m with
  | nil => exact .nil
  | @cons i r rs w ws aligned idx decoded rest ih =>
    have hw : im.code[i]?=some w := by rw [←List.head?_drop,h]; rfl
    have tail : im.code.drop (i+1)=ws++more := by rw [←List.drop_drop,h]; rfl
    exact .cons ⟨aligned,by rw [idx,hw]; exact decoded⟩ (ih tail)

theorem cert_join {im : Image} {xs ys : List Row} (a : Certified im xs) (b : Certified im ys) :
    Certified im (xs++ys) := by
  induction a with
  | nil => exact b
  | cons first _ ih => exact .cons first ih

theorem certified_mem {im : Image} {rs : List Row} (v : Certified im rs) {r : Row} (m : r∈rs) :
    r.Valid im := by
  induction v with
  | nil => cases m
  | cons ok rest ih =>
    rcases List.mem_cons.mp m with h | h
    · exact h ▸ ok
    · exact ih h

/-- A concrete run along a given list includes all intermediate PC and memory-alignment checks. -/
def walk (s : MachineState) : List Row → Option (MachineState × Nat)
  | [] => some (s,0)
  | r::rs =>
    if s.pc=r.pc then
      match r.op.effect s with
      | none => none
      | some next =>
        match walk next rs with
        | none => none
        | some (last,c) => some (last,r.op.price+c)
    else none

theorem real_path {im : Image} {rs : List Row} (v : ∀ r∈rs,r.Valid im)
    {s t : MachineState} {cost : Nat} (h : walk s rs=some (t,cost)) :
    Steps im s rs.length cost t := by
  induction rs generalizing s t cost with
  | nil =>
    cases Option.some.inj h
    exact Steps.refl _
  | cons r rs ih =>
    rw [walk] at h
    split at h
    next pc =>
      split at h
      next => contradiction
      next next he =>
        split at h
        next => contradiction
        next last c hw =>
          cases Option.some.inj h
          have htail := ih (fun x hx => v x (List.mem_cons_of_mem _ hx)) hw
          have step := Steps.step (real_fetch (v r List.mem_cons_self) pc)
            ((real_effect r.op s).trans he) htail
          simpa only [real_price, List.length_cons] using step
    next => contradiction

theorem walk_cost {rs : List Row} {s t : MachineState} {c : Nat}
    (h : walk s rs=some (t,c)) : c=(rs.map (fun r => r.op.price)).sum := by
  induction rs generalizing s t c with
  | nil => cases Option.some.inj h; rfl
  | cons r rs ih =>
    rw [walk] at h
    split at h
    next =>
      split at h
      next => contradiction
      next =>
        split at h
        next => contradiction
        next last k hw => cases Option.some.inj h; rw [ih hw]; rfl
    next => contradiction

def select (rows : List Row) (pcs : List Word) := rows.filter (fun r => pcs.contains r.pc)
theorem select_valid {im : Image} {rs : List Row} (v : Certified im rs) (pcs : List Word) :
    ∀ r∈select rs pcs,r.Valid im := fun _ h => certified_mem v (List.mem_filter.mp h).1
end ShrincsGolfCandidate.CounterRank.Micro
