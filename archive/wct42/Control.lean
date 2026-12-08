import ShrincsGolfCandidate.CounterRank.Micro

namespace ShrincsGolfCandidate.CounterRank.Control
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.Wct5.Machine.Rv
open ShrincsGolfCandidate.CounterRank.Micro

/-- The verifier runs the same way for every register and memory value. The only register
needed for byte-access safety is x31; `base=false` places no condition on its value. -/
structure Point where
  pc : Word
  base : Bool
  deriving DecidableEq

def Point.Holds (p : Point) (s : MachineState) : Prop :=
  s.pc=p.pc ∧ (p.base=true → s.getReg .x31=4096#64)

def Point.go (p : Point) (off : Word) : Point := ⟨p.pc+off,p.base⟩
def Point.writes (p : Point) (d : Reg) : Point := ⟨p.pc+4,p.base && decide (d≠.x31)⟩
def accessible (p : Point) (a : Reg) (i : BitVec 12) : Bool :=
  p.base && decide (a=.x31) && accessValid (4096#64+signExtend12 i) 1

def edges (p : Point) : Op → List Point
  | .lui d i => if d=.x31 ∧ i=1#20 then [⟨p.pc+4,true⟩] else [p.writes d]
  | .addi d .. | .andi d .. | .shl d .. | .shr d .. | .plus d .. | .bor d ..
  | .mul d .. | .divu d .. | .remu d .. => [p.writes d]
  | .load d a i => if accessible p a i then [p.writes d] else []
  | .store a _ i => if accessible p a i then [p.go 4] else []
  | .guard _ _ i => [p.go (signExtend13 i),p.go 4]
  | .jump i => [p.go (signExtend21 i)]
  | .halt => []

private theorem write_holds {p : Point} {s : MachineState} (h : p.Holds s) (d : Reg) (v : Word) :
    (p.writes d).Holds ((s.setReg d v).setPC (s.pc+4)) := by
  refine ⟨congrArg (fun k : Word => k+4) h.1,?_⟩
  intro a
  have b := Bool.and_eq_true_iff.mp a
  rw [MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (of_decide_eq_true b.2)]
  exact h.2 b.1

private theorem go_holds {p : Point} {s : MachineState} (h : p.Holds s) (off : Word) :
    (p.go off).Holds (s.setPC (s.pc+off)) :=
  ⟨congrArg (fun k : Word => k+off) h.1,fun b => (MachineState.getReg_setPC).trans (h.2 b)⟩

private theorem access_ok {p : Point} {s : MachineState} {a : Reg} {i : BitVec 12}
    (h : p.Holds s) (k : accessible p a i=true) : accessValid (s.getReg a+signExtend12 i) 1=true := by
  rcases Bool.and_eq_true_iff.mp k with ⟨ha,ok⟩
  rcases Bool.and_eq_true_iff.mp ha with ⟨hb,hr⟩
  have he : a=.x31 := of_decide_eq_true hr
  rw [he,h.2 hb]
  exact ok

private theorem write_result {p : Point} {s : MachineState} (h : p.Holds s) (d : Reg) (v : Word) :
    ∃ t, some ((s.setReg d v).setPC (s.pc+4))=some t ∧
      ∃ q∈[p.writes d],q.Holds t := ⟨_,rfl,_,List.mem_cons_self,write_holds h d v⟩

theorem edges_sound {p : Point} {s : MachineState} (h : p.Holds s) (o : Op)
    (nonempty : edges p o ≠ []) :
    ∃ t, o.effect s=some t ∧ ∃ q∈edges p o,q.Holds t := by
  cases o with
  | lui d i =>
    by_cases a : d=.x31 ∧ i=1#20
    · rcases a with ⟨rfl,rfl⟩
      refine ⟨_,rfl,⟨p.pc+4,true⟩,by simp [edges],congrArg (fun k : Word => k+4) h.1,?_⟩
      intro _; rfl
    · simpa only [Op.effect,edges,if_neg a] using (write_result h d (((i.zeroExtend 32) <<< 12).signExtend 64))
  | load d a i =>
    by_cases k : accessible p a i=true
    · simpa only [Op.effect,edges,if_pos k,if_pos (access_ok h k)] using
        (write_result h d ((s.getByte (s.getReg a+signExtend12 i)).zeroExtend 64))
    · simp [edges,k] at nonempty
  | store a b i =>
    by_cases k : accessible p a i=true
    · rw [edges,if_pos k]
      simp only [Op.effect,if_pos (access_ok h k)]
      refine ⟨_,rfl,_,List.mem_cons_self,congrArg (fun k : Word => k+4) h.1,?_⟩
      exact h.2
    · simp [edges,k] at nonempty
  | guard a b i =>
    by_cases k : ¬BitVec.ult (s.getReg a) (s.getReg b)
    · exact ⟨_,by simp [Op.effect,k],_,List.mem_cons_self,go_holds h _⟩
    · exact ⟨_,by simp [Op.effect,k],_,List.mem_cons_of_mem _ List.mem_cons_self,go_holds h _⟩
  | jump i => exact ⟨_,rfl,_,List.mem_cons_self,go_holds h _⟩
  | halt => exact False.elim (nonempty rfl)
  | _ => exact write_result h _ _

/-- A verified upper bound for actual charged ordinary transitions, before a HALT is
dispatched or the old verifier is entered. -/
def Reaches (im : Image) (s : MachineState) (ends : List Word) (limit : Nat) : Prop :=
  ∃ n c t, Steps im s n c t ∧ c≤limit ∧ t.pc∈ends

def Point.Good (im : Image) (ends : List Word) (p : Point) (k : Nat) :=
  ∀ s,p.Holds s → Reaches im s ends k

theorem end_good (im : Image) (ends : List Word) (p : Point) (h : p.pc∈ends) (k : Nat) :
    p.Good im ends k := fun s hs => ⟨0,0,s,.refl s,Nat.zero_le _,hs.1 ▸ h⟩

theorem step_good {im : Image} {ends : List Word} {p : Point} {o : Op} {k : Nat}
    (row : (Row.mk p.pc o).Valid im) (he : edges p o≠[])
    (next : ∀q∈edges p o, ∃ j, q.Good im ends j ∧ o.price+j≤k) : p.Good im ends k := by
  intro s hs
  rcases edges_sound hs o he with ⟨t,ht,q,hq,tq⟩
  rcases next q hq with ⟨j,hj,budget⟩
  rcases hj t tq with ⟨n,c,u,steps,hc,hu⟩
  refine ⟨n+1,o.price+c,u,?_,Nat.le_trans (Nat.add_le_add_left hc _) budget,hu⟩
  have step := Steps.step (real_fetch row hs.1) ((real_effect o s).trans ht) steps
  simpa only [real_price] using step

theorem can_weaken {im : Image} {ends : List Word} {p q : Point} (hp : q.pc=p.pc)
    (hb : p.base=true → q.base=true) {k : Nat} (h : p.Good im ends k) : q.Good im ends k :=
  fun s hs => h s ⟨hs.1.trans hp,fun b => hs.2 (hb b)⟩

structure Item where
  row : Row
  base : Bool
  cost : Nat

def Item.spot (i : Item) : Point := ⟨i.row.pc,i.base⟩

def Item.covers (i : Item) (q : Point) (k charge : Nat) : Bool :=
  decide (q.pc=i.row.pc) && (!i.base || q.base) && decide (charge+i.cost≤k)

def checkedRow (ends : List Word) (i : Item) (tail : List Item) : Bool :=
  ends.contains i.row.pc ||
  let es := edges i.spot i.row.op
  !es.isEmpty && es.all (fun q =>
    (ends.contains q.pc && decide (i.row.op.price≤i.cost)) ||
    tail.any (fun j => j.covers q i.cost i.row.op.price))

def check (ends : List Word) : List Item → Bool
  | [] => true
  | i::tail => checkedRow ends i tail && check ends tail

theorem check_sound {im : Image} {ends : List Word} {items : List Item}
    (valid : ∀ i∈items,i.row.Valid im) (passed : check ends items=true) :
    ∀ i∈items,i.spot.Good im ends i.cost := by
  induction items with
  | nil => intro _ h; cases h
  | cons i tail ih =>
    obtain ⟨hi,ht⟩ := Bool.and_eq_true_iff.mp passed
    have ok := ih (fun i h => valid i (List.mem_cons_of_mem _ h)) ht
    intro x hx
    rcases List.mem_cons.mp hx with eq | mem
    · subst x
      rcases Bool.or_eq_true_iff.mp hi with stop | instr
      · exact end_good im ends i.spot (List.contains_iff_mem.mp stop) i.cost
      · rcases Bool.and_eq_true_iff.mp instr with ⟨present,closed⟩
        apply step_good (valid i List.mem_cons_self)
        · intro empty
          change (!((edges i.spot i.row.op).isEmpty))=true at present
          rw [empty] at present
          contradiction
        · intro q hq
          rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp closed q hq) with stop | found
          · have a := Bool.and_eq_true_iff.mp stop
            refine ⟨0,end_good im ends q (List.contains_iff_mem.mp a.1) 0,?_⟩
            exact of_decide_eq_true a.2
          · rcases List.any_eq_true.mp found with ⟨j,hj,hc⟩
            obtain ⟨cl,cost⟩ := Bool.and_eq_true_iff.mp hc
            obtain ⟨peq,base⟩ := Bool.and_eq_true_iff.mp cl
            refine ⟨j.cost,can_weaken (p := j.spot) (of_decide_eq_true peq) ?_ (ok j hj),of_decide_eq_true cost⟩
            intro b
            change j.base=true at b
            simpa only [b,Bool.not_true,Bool.false_or] using base
    · exact ok x mem

def schedule (rows : List Row) (metadata : List (Bool × Nat)) : List Item :=
  rows.zipWith (fun r m => ⟨r,m.1,m.2⟩) metadata

theorem certify_schedule {im : Image} {ends : List Word} {rs : List Row} {metadata : List (Bool × Nat)}
    (rows : Certified im rs) (covers : (schedule rs metadata).map Item.row=rs)
    (ok : check ends (schedule rs metadata)=true) :
    ∀ i∈schedule rs metadata,i.spot.Good im ends i.cost := by
  apply check_sound _ ok
  intro i hi
  apply certified_mem rows
  rw [←covers]
  exact List.mem_map.mpr ⟨i,hi,rfl⟩

end ShrincsGolfCandidate.CounterRank.Control
