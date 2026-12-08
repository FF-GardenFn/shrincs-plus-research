import ShrincsGolfCandidate.V3Window.Colex
import Init.Omega

namespace ShrincsGolfCandidate.V3Window.Wire
open Colex

structure Lane where
  high : Nat
  mid : Nat
  low : Nat
  offset : Nat
  deriving DecidableEq

def fields (rad win c : Nat) : Lane :=
  ⟨c/(8192*rad), c/8192%rad, c%8192/win, c%win⟩
def number (rad win : Nat) (x : Lane) : Nat := 8192*(x.mid+rad*x.high)+x.low*win+x.offset

structure LaneLaw (r w g : Nat) : Prop where
  split : ∀ c, number r w (fields r w c)=c
  bounds : ∀ c, (fields r w c).mid<r ∧ (fields r w c).low<g ∧ (fields r w c).offset<w
  join : ∀ h m l e, m<r → l<g → e<w → fields r w (number r w ⟨h,m,l,e⟩)=⟨h,m,l,e⟩
  fitsWindow : ∀ c, c<2^23 → (c-c%w)+w≤2^23
  fitsTopWindow : ∀ c, c<2^22 → (c-c%w)+w≤2^22

theorem lane0 : LaneLaw 46 8 1024 := by
  constructor
  · intro c; simp only [number,fields]; omega
  · intro c; simp only [fields]; omega
  · intro h m l e hm hl he; simp only [number,fields,Lane.mk.injEq]; omega
  · intro c hc; omega
  · intro c hc; omega
theorem lane1 : LaneLaw 56 4 2048 := by
  constructor
  · intro c; simp only [number,fields]; omega
  · intro c; simp only [fields]; omega
  · intro h m l e hm hl he; simp only [number,fields,Lane.mk.injEq]; omega
  · intro c hc; omega
  · intro c hc; omega
theorem lane2 : LaneLaw 65 4 2048 := by
  constructor
  · intro c; simp only [number,fields]; omega
  · intro c; simp only [fields]; omega
  · intro h m l e hm hl he; simp only [number,fields,Lane.mk.injEq]; omega
  · intro c hc; omega
  · intro c hc; omega
theorem lane3 : LaneLaw 33 4 2048 := by
  constructor
  · intro c; simp only [number,fields]; omega
  · intro c; simp only [fields]; omega
  · intro h m l e hm hl he; simp only [number,fields,Lane.mk.injEq]; omega
  · intro c hc; omega
  · intro c hc; omega

def Middle (q : Quad) : Prop := q.a<46 ∧ q.b<56 ∧ q.c<65 ∧ q.d<33
def mixed (q : Quad) (r : Nat) := q.a+46*(q.b+56*(q.c+65*(q.d+33*r)))
def middle (z : Nat) : Quad := ⟨z%46,z/46%56,z/46/56%65,z/46/56/65%33⟩
def top (z : Nat) := z/46/56/65/33
def limit := 21416915520
theorem mixed_range {q : Quad} {r : Nat} (hm : Middle q) (hr : r<3876) : mixed q r<limit := by
  obtain ⟨ha,hb,hc,hd⟩ := hm; unfold mixed limit; omega
theorem middle_bound (z : Nat) : Middle (middle z) := by simp only [Middle,middle]; omega
theorem top_bound {z : Nat} (h : z<limit) : top z<3876 := by unfold limit at h; unfold top; omega
theorem mixed_again (z : Nat) : mixed (middle z) (top z)=z := by
  simp only [mixed,middle,top]; omega
theorem middle_mixed {q : Quad} (h : Middle q) (r : Nat) : middle (mixed q r)=q := by
  cases q with | mk a b c d =>
    change a<46 ∧ b<56 ∧ c<65 ∧ d<33 at h
    simp only [middle,mixed,Quad.mk.injEq]; omega
theorem top_mixed {q : Quad} (h : Middle q) (r : Nat) : top (mixed q r)=r := by
  obtain ⟨ha,hb,hc,hd⟩ := h; simp only [mixed,top]; omega

end ShrincsGolfCandidate.V3Window.Wire
