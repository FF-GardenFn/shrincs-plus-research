import ShrincsGolfCandidate.V3Window.CounterWire
import Init.Data.BitVec.Lemmas
import Init.Omega

namespace ShrincsGolfCandidate.V3Window.Wire
open Colex
set_option maxRecDepth 8192

structure Iso (α β : Type) where
  to : α → β
  inv : β → α
  inv_to : ∀ a, inv (to a)=a
  to_inv : ∀ b, to (inv b)=b

def same (α : Type) : Iso α α := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
def cons {n : Nat} {α : Type} (w : Nat) (i : Iso (BitVec n) α) :
    Iso (BitVec (w+n)) (BitVec w × α) where
  to x := (x.extractLsb' n w,i.to (x.extractLsb' 0 n))
  inv | (h,t) => h ++ i.inv t
  inv_to x := by
    change x.extractLsb' n w ++ i.inv (i.to (x.extractLsb' 0 n))=x
    rw [i.inv_to,BitVec.extractLsb'_append_extractLsb']
  to_inv := by rintro ⟨h,t⟩; simp only [BitVec.extractLsb'_append_eq_left,BitVec.extractLsb'_append_eq_right,i.to_inv]

abbrev Prefix := BitVec (8*2912)
abbrev Long := BitVec (8*2944)
abbrev Short := BitVec (8*2942)
structure Common where
  nodes : Prefix
  w02 : BitVec 41
  w13 : BitVec 44
  bgs : BitVec 55

structure Big where
  common : Common
  f : BitVec 25
  a : BitVec 23
  b : BitVec 23
  c : BitVec 23
  d : BitVec 22
structure Small where
  common : Common
  group : BitVec 22
  a : BitVec 10
  b : BitVec 11
  c : BitVec 11
  d : BitVec 11
  z : BitVec 35
structure Residues where
  f : BitVec 3
  a : BitVec 3
  b : BitVec 2
  c : BitVec 2
  d : BitVec 2

def longSlices := cons 9 (cons 55 (cons 16 (cons 22 (cons 23 (cons 23 (cons 44 (cons 23 (cons 41 (same Prefix)))))))))
def shortSlices := cons 35 (cons 11 (cons 11 (cons 11 (cons 10 (cons 22 (cons 55 (cons 44 (cons 41 (same Prefix)))))))))
def splitF := cons 9 (same (BitVec 16))
def msgWindow := cons 22 (same (BitVec 3))

def bigView : Iso Long Big where
  to x := let (fh,g,fl,d,c,b,bitsB,a,bitsA,n) := longSlices.to x
          ⟨⟨n,bitsA,bitsB,g⟩,splitF.inv (fh,fl),a,b,c,d⟩
  inv v := let (fh,fl) := splitF.to v.f
           longSlices.inv (fh,v.common.bgs,fl,v.d,v.c,v.b,v.common.w13,v.a,v.common.w02,v.common.nodes)
  inv_to x := by
    obtain ⟨⟨fh,g,fl,d,c,b,bitsB,a,bitsA,n⟩,rfl⟩ : ∃ t, x=longSlices.inv t := ⟨_,(longSlices.inv_to x).symm⟩
    simp only [longSlices.to_inv,splitF.to_inv]
  to_inv v := by
    obtain ⟨⟨n,x,y,g⟩,f,a,b,c,d⟩ := v
    obtain ⟨⟨hi,lo⟩,rfl⟩ : ∃ t, f=splitF.inv t := ⟨_,(splitF.inv_to f).symm⟩
    simp only [longSlices.to_inv,splitF.to_inv]

def smallView : Iso Short Small where
  to x := let (z,d,c,b,a,f,g,bitsB,bitsA,n) := shortSlices.to x
          ⟨⟨n,bitsA,bitsB,g⟩,f,a,b,c,d,z⟩
  inv v := shortSlices.inv (v.z,v.d,v.c,v.b,v.a,v.group,v.common.bgs,v.common.w13,v.common.w02,v.common.nodes)
  inv_to x := by
    obtain ⟨⟨z,d,c,b,a,f,g,bitsB,bitsA,n⟩,rfl⟩ : ∃ t, x=shortSlices.inv t := ⟨_,(shortSlices.inv_to x).symm⟩
    simp only [shortSlices.to_inv]
  to_inv v := by
    obtain ⟨⟨n,x,y,g⟩,f,a,b,c,d,z⟩ := v; simp only [shortSlices.to_inv]

def raw (p : Big) : Quad := ⟨p.a.toNat,p.b.toNat,p.c.toNat,p.d.toNat⟩
def code (s : Small) : CounterCode := ⟨⟨s.a.toNat,s.b.toNat,s.c.toNat,s.d.toNat⟩,s.z.toNat⟩
def off (r : Residues) : Quad := ⟨r.a.toNat,r.b.toNat,r.c.toNat,r.d.toNat⟩
def big (cm : Common) (f : BitVec 25) (q : Quad) : Big :=
  ⟨cm,f,BitVec.ofNat 23 q.a,BitVec.ofNat 23 q.b,BitVec.ofNat 23 q.c,BitVec.ofNat 22 q.d⟩
def small (cm : Common) (g : BitVec 22) (z : CounterCode) : Small :=
  ⟨cm,g,BitVec.ofNat 10 z.low.a,BitVec.ofNat 11 z.low.b,BitVec.ofNat 11 z.low.c,BitVec.ofNat 11 z.low.d,BitVec.ofNat 35 z.z⟩
def res (f : BitVec 3) (q : Quad) : Residues :=
  ⟨f,BitVec.ofNat 3 q.a,BitVec.ofNat 2 q.b,BitVec.ofNat 2 q.c,BitVec.ofNat 2 q.d⟩
theorem raw_range (p : Big) : InRange (raw p) := ⟨p.a.isLt,p.b.isLt,p.c.isLt,p.d.isLt⟩
theorem off_range (r : Residues) : Off (off r) := ⟨r.a.isLt,r.b.isLt,r.c.isLt,r.d.isLt⟩
theorem from_big (cm : Common) (f : BitVec 25) {q : Quad} (ok : InRange q) : raw (big cm f q)=q := by
  obtain ⟨a,b,c,d⟩ := ok
  simp only [raw,big,BitVec.toNat_ofNat,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt d]
theorem to_big (p : Big) : big p.common p.f (raw p)=p := by
  cases p; simp only [big,raw,BitVec.ofNat_toNat,BitVec.setWidth_eq]
theorem from_small (cm : Common) (g : BitVec 22) {z : CounterCode} (ok : Usable z) : code (small cm g z)=z := by
  obtain ⟨hz,⟨a,b,c,d⟩,_⟩ := ok
  have mz : z.z<2^35 := Nat.lt_trans hz (by decide : limit<2^35)
  simp only [code,small,BitVec.toNat_ofNat,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt d,Nat.mod_eq_of_lt mz]
theorem to_small (p : Small) : small p.common p.group (code p)=p := by
  cases p; simp only [small,code,BitVec.ofNat_toNat,BitVec.setWidth_eq]
theorem from_res (f : BitVec 3) {q : Quad} (ok : Off q) : off (res f q)=q := by
  obtain ⟨a,b,c,d⟩ := ok
  simp only [res,off,BitVec.toNat_ofNat,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt d]

def pack (x : Long) : Option Short :=
  let p := bigView.to x
  if Colex.Fits (highs (raw p)) then
    some (smallView.inv (small p.common (msgWindow.to p.f).1 (enc (raw p))))
  else none

def restore (x : Short) (r : Residues) : Option Long :=
  let s := smallView.to x
  if Usable (code s) then
    some (bigView.inv (big s.common (msgWindow.inv (s.group,r.f)) (decoded (code s) (off r))))
  else none

def honestOffsets (x : Long) : Residues :=
  let p := bigView.to x
  res (msgWindow.to p.f).2 (offsets (raw p))

/-- Every successfully restored exact short string maps back to that unique string.
This holds even if a different oracle selects a different offset. -/
theorem repacks {x : Short} {r : Residues} {y : Long} (restored : restore x r=some y) : pack y=some x := by
  obtain ⟨s,rfl⟩ : ∃ s,x=smallView.inv s := ⟨_,(smallView.inv_to x).symm⟩
  simp only [restore,smallView.to_inv] at restored
  split at restored
  next ok =>
    obtain rfl := Option.some.inj restored
    obtain ⟨fit,again⟩ := enc_decoded ok (off_range r)
    simp only [pack,bigView.to_inv,from_big _ _ (decoded_in_range ok (off_range r)),if_pos fit,again]
    change some (smallView.inv (small s.common (msgWindow.to (msgWindow.inv (s.group,r.f))).1 (code s)))=_
    rw [msgWindow.to_inv,to_small]
  next => contradiction

/-- Each representable expanded string has its own original signature as the expansion
when the actual low counter bits are supplied. No good-hash assumption is needed here. -/
theorem restores_signed {x : Long} {y : Short} (packed : pack x=some y) : restore y (honestOffsets x)=some x := by
  obtain ⟨p,rfl⟩ : ∃ p,x=bigView.inv p := ⟨_,(bigView.inv_to x).symm⟩
  simp only [pack,bigView.to_inv] at packed
  split at packed
  next fit =>
    obtain rfl := Option.some.inj packed
    have ok := usable_enc (raw_range p) fit
    have ow := (field_bounds (raw p)).2.2
    simp only [restore,smallView.to_inv,from_small _ _ ok,if_pos ok,honestOffsets,bigView.to_inv,from_res _ ow,decoded_enc fit]
    change some (bigView.inv (big p.common (msgWindow.inv ((msgWindow.to p.f).1,(msgWindow.to p.f).2)) (raw p)))=_
    rw [←Prod.eta (p:=msgWindow.to p.f),msgWindow.inv_to,to_big]
  next => contradiction

theorem unique_short {x y : Short} {r t : Residues} {w : Long} (a : restore x r=some w) (b : restore y t=some w) :
    x=y := Option.some.inj ((repacks a).symm.trans (repacks b))

end ShrincsGolfCandidate.V3Window.Wire
