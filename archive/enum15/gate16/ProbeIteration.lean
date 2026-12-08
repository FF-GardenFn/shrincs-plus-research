import ShrincsGolfCandidate.Enum15.Full.Gate16.ProbeEdges
import Init.Omega
namespace ShrincsGolfCandidate.Enum15.Full.Gate16
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv
set_option maxRecDepth 8192

/-- Actual runtime memory: each indicated 16-byte cell has two valid aligned LD addresses
and spells the indicated prefix count. Caller code must establish this before the loop. -/
def readsRow (mem : Word → Word) (row : Word) (cap : Nat) (p : Nat → Nat) : Prop :=
  ∀ i, i≤cap → ∃ hi lo : Word, let a := row+ix (16*i)
    accessValid (a+8) 8=true ∧ accessValid a 8=true ∧
    mem (a+8)=hi ∧ mem a=lo ∧ wide hi lo=p i

structure AtBounds (s : MachineState) (row th tl : Word) (l h : Nat) : Prop where
  pc : s.pc=nextPC l h
  lower : s.getReg .x20=ix l
  upper : s.getReg .x25=ix h
  base : s.getReg .x19=row
  high : s.getReg .x24=th
  low : s.getReg .x23=tl

def newL (p : Nat → Nat) (target l h : Nat) := if target<p (mid l h) then l else mid l h+1
def newH (p : Nat → Nat) (target l h : Nat) := if target<p (mid l h) then mid l h else h

/-- Machine refinement of one ordinary midpoint/probe/update, including the exit test. -/
theorem probe_iteration (d : List Byte) (s : MachineState) (row th tl : Word) (p : Nat → Nat)
    (cap l h : Nat) (mem : readsRow s.mem row cap p) (state : AtBounds s row th tl l h)
    (ord : l<h) (size : h≤cap) (bound : cap≤524) :
    ∃ t k, Steps (verifyImage d) s k k t ∧ k≤18 ∧
      AtBounds t row th tl (newL p (wide th tl) l h) (newH p (wide th tl) l h) ∧ t.mem=s.mem := by
  have pc : s.pc=0x2848#64 := by rw [state.pc,nextPC,if_pos ord]
  obtain ⟨a,head,apc,addr,am,ad,al,ah,ar,atlo,athi,aa,ml,mh⟩ :=
    midpoint_address d s row l h pc state.base state.lower state.upper ord (by omega)
  obtain ⟨hi,lo,vh,vl,mhi,mlo,value⟩ := mem (mid l h) (by omega)
  obtain ⟨b,n,cmp,nlen,frame,decision⟩ :=
    compare_prefix_cell d a _ hi lo th tl apc addr (athi.trans state.high) (atlo.trans state.low) vh vl
      (by change a.mem _=hi;rw [aa];exact mhi) (by change a.mem _=lo;rw [aa];exact mlo)
  obtain ⟨ba,br,bl,btlo,bthi,bh,bm,bd⟩ := frame
  have close (v : MachineState) (x y k : Nat) (lat : latchAt v x y) (xy : x≤y) (yc : y≤524)
      (reach : Steps (verifyImage d) s k k v) (cost : k≤17)
      (keep : kept b v) : ∃ t k, Steps (verifyImage d) s k k t ∧ k≤18 ∧ AtBounds t row th tl x y ∧ t.mem=s.mem := by
    obtain ⟨vm,vr,vtlo,vthi⟩ := keep
    have last := latch_step d v x y lat xy yc
    obtain ⟨_,lx,_,hy⟩ := lat
    let t := v.setPC (nextPC x y)
    refine ⟨t,k+1,join_steps reach last,by omega,?_,vm.trans (ba.trans aa)⟩
    exact ⟨rfl,lx,hy,vr.trans (br.trans ar),vthi.trans (bthi.trans (athi.trans state.high)),
      vtlo.trans (btlo.trans (atlo.trans state.low))⟩
  by_cases go : wide th tl<p (mid l h)
  · have high : wide th tl<wide hi lo := by rw [value];exact go
    rw [if_pos high] at decision
    obtain ⟨v,edge,lat,keep⟩ := upper_edge d b l (mid l h) decision.1 (bl.trans al) (bm.trans am) (by omega)
    simp only [newL,newH,if_pos go]
    exact close v l (mid l h) (5+n+2) lat ml (by omega) (join_steps (join_steps head cmp) edge) (by omega) keep
  · have low : ¬wide th tl<wide hi lo := by rw [value];exact go
    rw [if_neg low] at decision
    obtain ⟨v,edge,lat,keep⟩ := lower_edge d b l h ord (by omega) decision.1 decision.2.1 (bl.trans al)
      (bd.trans ad) (bh.trans ah)
    simp only [newL,newH,if_neg go]
    exact close v (mid l h+1) h (5+n+7) lat (by omega) (by omega) (join_steps (join_steps head cmp) edge)
      (by have := decision.2.2;omega) keep

end ShrincsGolfCandidate.Enum15.Full.Gate16
