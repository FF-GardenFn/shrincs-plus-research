import Init.Omega

namespace ShrincsGolfCandidate.Shared50

structure Cell where
  base : Nat
  width : Nat
  stride : Nat
  deriving DecidableEq, Repr

structure Hit where
  cell : Cell
  x : Nat
  rest : Nat
  deriving DecidableEq, Repr

structure Outcome where
  calls : Nat
  slots : Nat
  hit : Option Hit
  deriving DecidableEq, Repr

def code (c : Cell) (x r : Nat) := (x-c.base)*c.stride+r

def later (n : Nat) (o : Outcome) : Outcome := ⟨n+o.calls, 1+o.slots, o.hit⟩

/-- A skipped row consumes a reserved slot but issues no public query. -/
def scan (p : Nat → Bool) (s : Nat) : List Cell → Outcome
  | [] => ⟨0,0,none⟩
  | c :: cs =>
    if 0<c.stride ∧ s/c.stride<c.width then
      if p (c.base+s/c.stride) then ⟨1,1,some ⟨c,c.base+s/c.stride,s%c.stride⟩⟩
      else later 1 (scan p s cs)
    else later 0 (scan p s cs)

theorem calls_le_slots (p : Nat → Bool) (s : Nat) (cs : List Cell) :
    (scan p s cs).calls ≤ (scan p s cs).slots ∧ (scan p s cs).slots ≤ cs.length := by
  induction cs with
  | nil => simp [scan]
  | cons c cs ih =>
    simp only [List.length_cons, scan]
    split
    · split
      · simp
      · simp only [later]; omega
    · simp only [later]; omega

theorem scan_inverse (p : Nat → Bool) (s : Nat) (cs : List Cell) {h : Hit}
    (ok : (scan p s cs).hit = some h) :
    code h.cell h.x h.rest = s ∧ h.rest<h.cell.stride ∧ p h.x=true := by
  induction cs with
  | nil => simp [scan] at ok
  | cons c cs ih =>
    simp only [scan] at ok
    split at ok
    next hv =>
      split at ok
      next hp =>
        cases ok
        refine ⟨?_,Nat.mod_lt _ hv.1,hp⟩
        simp only [code,Nat.add_sub_cancel_left]
        rw [Nat.mul_comm,Nat.div_add_mod]
      next => exact ih ok
    next => exact ih ok

theorem find_target (p : Nat → Bool) (c : Cell) (post : List Cell) {x r : Nat}
    (hx : c.base≤x) (hw : x<c.base+c.width) (hr : r<c.stride) (hit : p x=true) :
    scan p (code c x r) (c::post) = ⟨1,1,some ⟨c,x,r⟩⟩ := by
  have hs : 0<c.stride := by omega
  have hd : code c x r / c.stride = x-c.base := by
    simp [code,Nat.mul_comm (x-c.base) c.stride,Nat.mul_add_div hs,Nat.div_eq_of_lt hr]
  have hm : code c x r % c.stride = r := by
    simp [code,Nat.mul_comm (x-c.base) c.stride,Nat.mod_eq_of_lt hr]
  simp [scan,hd,hm,hs,show x-c.base<c.width by omega,show c.base+(x-c.base)=x by omega,hit]

/-- Earlier rows lie strictly before the global first hit. Other, later hits are unrestricted. -/
theorem first_hit (p : Nat → Bool) (c : Cell) (pre post : List Cell) {x r : Nat}
    (hx : c.base≤x) (hw : x<c.base+c.width) (hr : r<c.stride) (hit : p x=true)
    (first : ∀ y<x, p y=false) (before : ∀ a ∈ pre, a.base+a.width≤x) :
    (scan p (code c x r) (pre ++ c::post)).hit = some ⟨c,x,r⟩ ∧
    (scan p (code c x r) (pre ++ c::post)).slots = pre.length+1 := by
  induction pre with
  | nil => simp [find_target p c post hx hw hr hit]
  | cons a pre ih =>
    have bound := before a (by simp)
    have tailHit := ih (fun y hy => before y (List.mem_cons_of_mem a hy))
    simp only [List.cons_append,List.length_cons,scan]
    split
    next ha =>
      have hq : a.base+code c x r/a.stride<x := by omega
      simp [first _ hq,later,tailHit.1,tailHit.2,Nat.add_comm]
    next => simp [later,tailHit.1,tailHit.2,Nat.add_comm]

/-- Composition charges only actual queries and hands budget minus reserved slots to the next stage. -/
theorem amortized_step {b : Nat} (p : Nat → Bool) (s : Nat) (cs : List Cell)
    (table : cs.length≤b) {next : Nat} (hn : next≤b-(scan p s cs).slots) :
    (scan p s cs).calls + next ≤ b := by
  have h := calls_le_slots p s cs
  omega

end ShrincsGolfCandidate.Shared50
