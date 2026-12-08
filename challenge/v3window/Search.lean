import ShrincsGolfCandidate.V3Window.ByteWire

namespace ShrincsGolfCandidate.V3Window.Wire
open Colex
set_option maxRecDepth 8192

/-- Each site can depend on all preceding recovered counters. The oracle, message, key
and common signature bytes are held fixed when supplying this predicate. -/
abbrev Predicates := List Nat → Nat → Bool

def seek (p : Nat → Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | w+1, start => if p start then some start else seek p w (start+1)

def First (p : Nat → Bool) (x : Nat) := p x=true ∧ ∀ i, i<x → p i=false

theorem seek_complete {p : Nat → Bool} {x start w : Nat} (good : First p x)
    (lo : start≤x) (hi : x<start+w) : seek p w start=some x := by
  induction w generalizing start with
  | zero => omega
  | succ w ih =>
    by_cases h : start=x
    · subst start; simp [seek,good.1]
    · have lt : start<x := by omega
      simp only [seek,good.2 start lt,Bool.false_eq_true,if_false]
      exact ih (by omega) (by omega)

theorem seek_sound {p : Nat → Bool} {x start w : Nat} (hit : seek p w start=some x) :
    start≤x ∧ x<start+w ∧ p x=true ∧ ∀ i, start≤i → i<x → p i=false := by
  induction w generalizing start with
  | zero => cases hit
  | succ w ih =>
    cases h : p start with
    | true =>
      simp only [seek,h,if_true,Option.some.injEq] at hit
      subst x; exact ⟨by omega,by omega,h,by intros; omega⟩
    | false =>
      simp only [seek,h,Bool.false_eq_true,if_false] at hit
      obtain ⟨a,b,c,d⟩ := ih hit
      refine ⟨by omega,by omega,c,?_⟩
      intro i lo hi; by_cases he : i=start
      · simpa only [he] using h
      · exact d i (by omega) hi

def Firsts (p : Predicates) (f : Nat) (q : Quad) : Prop :=
  First (p []) f ∧ First (p [f]) q.a ∧ First (p [f,q.a]) q.b ∧
  First (p [f,q.a,q.b]) q.c ∧ First (p [f,q.a,q.b,q.c]) q.d

def scan (p : Predicates) (g : Nat) (q : Quad) : Option Residues := do
  let f ← seek (p []) 8 g
  let a ← seek (p [f]) 8 q.a
  let b ← seek (p [f,a]) 4 q.b
  let c ← seek (p [f,a,b]) 4 q.c
  let d ← seek (p [f,a,b,c]) 4 q.d
  return res (BitVec.ofNat 3 (f-g)) ⟨a-q.a,b-q.b,c-q.c,d-q.d⟩

theorem scan_honest {p : Predicates} {f g : Nat} {q base e : Quad} (first : Firsts p f q)
    (fg : g≤f ∧ f<g+8) (inWin : Off e)
    (atOffset : base.a+e.a=q.a ∧ base.b+e.b=q.b ∧ base.c+e.c=q.c ∧ base.d+e.d=q.d) :
    scan p g base=some (res (BitVec.ofNat 3 (f-g)) e) := by
  obtain ⟨af,aa,ab,ac,ad⟩ := first
  obtain ⟨wa,wb,wc,wd⟩ := inWin
  obtain ⟨a,b,c,d⟩ := atOffset
  have hf := seek_complete af fg.1 fg.2
  have ha := @seek_complete _ _ base.a 8 aa (by omega) (by omega)
  have hb := @seek_complete _ _ base.b 4 ab (by omega) (by omega)
  have hc := @seek_complete _ _ base.c 4 ac (by omega) (by omega)
  have hd := @seek_complete _ _ base.d 4 ad (by omega) (by omega)
  simp only [scan,hf,ha,hb,hc,hd,bind,Option.bind_some,pure]
  have a' : q.a-base.a=e.a := by omega
  have b' : q.b-base.b=e.b := by omega
  have c' : q.c-base.c=e.c := by omega
  have d' : q.d-base.d=e.d := by omega
  rw [a',b',c',d']

theorem msg_group (f : BitVec 25) : (msgWindow.to f).1.toNat=f.toNat/8 ∧ (msgWindow.to f).2.toNat=f.toNat%8 := by
  change (f.toNat >>> 3) % 2^22=f.toNat/8 ∧ (f.toNat >>> 0) % 2^3=f.toNat%8
  simp only [Nat.shiftRight_eq_div_pow]
  have h := f.isLt
  change f.toNat<33554432 at h
  change f.toNat/8%4194304=f.toNat/8 ∧ f.toNat/1%8=f.toNat%8
  rw [Nat.mod_eq_of_lt (by omega : f.toNat/8<4194304),Nat.div_one]
  exact ⟨rfl,rfl⟩

theorem msg_position (f : BitVec 25) :
    ((msgWindow.to f).1.toNat*8≤f.toNat ∧ f.toNat<(msgWindow.to f).1.toNat*8+8) ∧
    BitVec.ofNat 3 (f.toNat-(msgWindow.to f).1.toNat*8)=(msgWindow.to f).2 := by
  obtain ⟨hi,lo⟩ := msg_group f
  constructor
  · rw [hi]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,hi,lo]
    change (f.toNat-f.toNat/8*8)%8=f.toNat%8; omega

theorem bind_witness {α β : Type} {o : Option α} {k : α → Option β} {y : β}
    (ok : o.bind k=some y) : ∃ r, o=some r ∧ k r=some y := by
  cases o with
  | none => cases ok
  | some r => exact ⟨r,rfl,ok⟩

theorem bind_answers {α β : Type} {o : Option α} {k : α → Option β} {r : α} {y : β}
    (h : o=some r) (ok : k r=some y) : o.bind k=some y := h ▸ ok

end ShrincsGolfCandidate.V3Window.Wire
