import Init
import Init.Omega

namespace ShrincsGolfCandidate.Enum15.Full.Root20
def liftNode (q f j : Nat) := 65536*(20*q+j)+f
def lifts (q f : Nat) :=
  ((List.range 20).map (liftNode q f)).filter fun x => decide (x < 67*2^121)

theorem true_node (x : Nat) :
    liftNode ((x/65536)/20) (x%65536) ((x/65536)%20)=x := by
  unfold liftNode;rw [Nat.div_add_mod,Nat.div_add_mod]
theorem true_node_mem (x : Nat) (hx : x<67*2^121) :
    x∈lifts ((x/65536)/20) (x%65536) := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_map.mpr ⟨(x/65536)%20,List.mem_range.mpr (Nat.mod_lt _ (by decide)),true_node x⟩,decide_eq_true hx⟩
theorem lift_projects (q f j : Nat) (hf : f<65536) (hj : j<20) :
    (liftNode q f j /65536)/20=q ∧ liftNode q f j%65536=f := by
  unfold liftNode;omega
theorem different_candidates (q f i j : Nat) (h : i≠j) : liftNode q f i≠liftNode q f j := by
  unfold liftNode;omega
theorem at_most_twenty (q f : Nat) : (lifts q f).length≤20 := by
  unfold lifts
  calc
    _ ≤ ((List.range 20).map (liftNode q f)).length := List.length_filter_le ..
    _ = 20 := by simp
theorem last_partial (f j : Nat) (hf : f<65536) :
    liftNode ((67*2^121-1)/(20*65536)) f j <67*2^121 ↔ j<4 := by
  unfold liftNode;omega

/-- Each terminal look-up costs one, including an answer already in the shared table. -/
def scan {α : Type} (a : α → Bool) : List α → Nat × Option α
  | [] => (0,none)
  | x::xs => if a x then (1,some x) else let t:=scan a xs;(1+t.1,t.2)

theorem scan_bound {α : Type} (a : α → Bool) (xs : List α) : (scan a xs).1≤xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    by_cases h:a x=true <;> simp [scan,h] <;> omega
theorem scan_sound {α : Type} (a : α → Bool) (xs : List α) (x : α)
    (h : (scan a xs).2=some x) : x∈xs ∧ a x=true := by
  induction xs with
  | nil => simp [scan] at h
  | cons y ys ih =>
    by_cases hy:a y=true
    · simp [scan,hy] at h;subst x;exact ⟨List.mem_cons_self,hy⟩
    · simp [scan,hy] at h
      exact ⟨List.mem_cons_of_mem _ (ih h).1,(ih h).2⟩
theorem scan_complete {α : Type} (a : α → Bool) (xs : List α) (x : α)
    (mem : x∈xs) (yes : a x=true) : ∃ y,(scan a xs).2=some y := by
  induction xs with
  | nil => simp at mem
  | cons z zs ih =>
    by_cases hz : a z=true
    · exact ⟨z,by simp [scan,hz]⟩
    · have inside : x∈zs := by
        rcases List.mem_cons.mp mem with eq|tail
        · subst z;contradiction
        · exact tail
      obtain ⟨y,hh⟩:=ih inside
      exact ⟨y,by simpa [scan,hz] using hh⟩

theorem honest_terminal (x : Nat) (hx : x<67*2^121) (a : Nat → Bool) (good : a x=true) :
    ∃ y,(scan a (lifts ((x/65536)/20) (x%65536))).2=some y :=
  scan_complete _ _ x (true_node_mem x hx) good

/-- Byte-for-byte projection matters even when the message has been signed before. -/
theorem fresh_completion {Msg Long Short : Type} (project : Long → Short)
    (log : List (Msg × Long)) (m : Msg) (s : Short) (x : Long) (hx : project x=s)
    (fresh : (m,s) ∉ log.map (fun z => (z.1,project z.2))) : (m,x)∉log := by
  intro mem;apply fresh;rw [← hx]
  exact List.mem_map.mpr ⟨(m,x),mem,rfl⟩

def prfFloor : Nat → Nat → Nat
  | 0, base => if base<416 then 11 else 0
  | h+1, base => prfFloor h (2*base)+prfFloor h (2*base+1)
theorem structural_arithmetic : prfFloor 9 0=4576 ∧ 2345≤4576 := by decide +kernel

/-- Fixed-oracle winning transcripts, conditional on the companion and machine interfaces.
The public prefix and all tries are paid at their actual costs; the full companion verifies
again. No assumption that the matching candidate is unique, fresh or genuine. -/
theorem charged_completion {Msg Long Short : Type} (project : Long → Short)
    (log : List (Msg×Long)) (m : Msg) (s : Short) (xs : List Long) (a : Long → Bool)
    (x : Long) (won : (scan a xs).2=some x)
    (projected : ∀ y∈xs,project y=s) (fresh : (m,s) ∉ log.map (fun z => (z.1,project z.2)))
    (external pre key signing requests again Q : Nat) (reqs : requests≤signing)
    (pay : again≤key)
    (real : key+signing+external+pre+(scan a xs).1≤Q) :
    a x=true ∧ (m,x)∉log ∧ external+pre+(scan a xs).1+requests+again≤Q := by
  obtain ⟨mem,ok⟩:=scan_sound a xs x won
  exact ⟨ok,fresh_completion project log m s x (projected x mem) fresh,by omega⟩
end ShrincsGolfCandidate.Enum15.Full.Root20
