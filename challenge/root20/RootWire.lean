import Canonical
import Init.Omega

namespace ShrincsGolfCandidate.Enum15.Full.Root20
set_option exponentiation.threshold 24000
set_option maxRecDepth 8192
abbrev M : Nat := 67*2^121

def width (i : Nat) : Nat :=
  if i<12 then 121 else if i=12 then 94 else if i<141 then 122
  else if i=144 ∨ i=153 ∨ i=162 ∨ i=172 then 99 else if i=180 then 95 else 121
def cap (i : Nat) : Nat :=
  if i<12 then 141*2^121 else if i=12 then 2^94 else if i<141 then 67*2^122 else M
def divisor (i : Nat) : Nat :=
  if i=144 ∨ i=153 then 56317 else if i=162 then 54837 else if i=172 then 55810
  else if i=180 then 20*65536 else 1
def ceilDiv (m n : Nat) := (m+n-1)/n
def qsize (i : Nat) := ceilDiv (cap i) (divisor i)
def hr (i : Nat) := ceilDiv (qsize i) (2^width i)
def widths20 := (List.range 181).map width
def low20 := widths20.map fun w => 2^w
def high20 := [1171091,1171091,1140304,1160539] ++ ((List.range 181).filter (· != 12)).map hr

theorem size_low : widths20.sum=21888 := by decide +kernel
theorem size_high : 2^1215<high20.prod ∧ high20.prod<2^1216 := by decide +kernel
theorem low_prod20 : low20.prod=2^21888 := by rw [low20,powers_prod,size_low]
theorem limits20 : 1216+21888=8*2888 ∧ 4121*2888/5024=2368 ∧ 2888*200=577600 ∧
    2344+20=2364 ∧ 2364≤2368 := by decide +kernel

structure Packet where
  low : Fields low20
  high : Fields high20

def put (p : Packet) : BitVec 23104 :=
  (BitVec.ofNat 21888 (number _ p.low)) ++ (BitVec.ofNat 1216 (number _ p.high))
def cut (w : BitVec 23104) := (w.extractLsb' 1216 21888,w.extractLsb' 0 1216)
def shape (w : BitVec 23104) : Option Packet := do
  let l ← digits low20 (cut w).1.toNat
  let h ← digits high20 (cut w).2.toNat
  return ⟨l,h⟩

theorem cut_cat (l : BitVec 21888) (h : BitVec 1216) : cut (l++h)=(l,h) := by
  simp only [cut,BitVec.extractLsb'_append_eq_left,BitVec.extractLsb'_append_eq_right]
theorem cat_cut (w : BitVec 23104) : (cut w).1 ++ (cut w).2=w := by
  simp only [cut,BitVec.extractLsb'_append_extractLsb']
theorem shape_put (p : Packet) : shape (put p)=some p := by
  rcases p with ⟨l,h⟩
  have hl : number _ l<2^21888 := low_prod20 ▸ number_lt _ l
  have hh : number _ h<2^1216 := Nat.lt_trans (number_lt _ h) size_high.2
  simp [put,shape,cut_cat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hh,digits_number]
theorem put_shape (w : BitVec 23104) (p : Packet) (ok : shape w=some p) : put p=w := by
  rcases e:cut w with ⟨lo,hi⟩
  cases a:digits low20 lo.toNat with
  | none => simp [shape,e,a] at ok
  | some l =>
    cases b:digits high20 hi.toNat with
    | none => simp [shape,e,a,b] at ok
    | some h =>
      simp [shape,e,a,b] at ok;subst p
      rw [put,number_digits _ _ _ a,number_digits _ _ _ b]
      simpa [BitVec.ofNat_toNat,e] using cat_cut w

/-- Four counter digits precede the high parts of all nodes except the salt. -/
def quotientAt (p : Packet) (i : Nat) : Nat :=
  let lo := (values low20 p.low)[i]?.getD 0
  let high := if i=12 then 0 else (values high20 p.high)[4+i-(if 12<i then 1 else 0)]?.getD 0
  lo+2^width i*high

/-- The rounded high radix can contain a partly occupied last bucket. -/
def legal (p : Packet) := (List.range 181).all fun i => decide (quotientAt p i < qsize i)
def decode (w : BitVec 23104) : Option Packet := do
  let p ← shape w
  if legal p then some p else none

theorem decode_put (p : Packet) (h : legal p=true) : decode (put p)=some p := by
  simp [decode,shape_put,h]
theorem put_decode (w : BitVec 23104) (p : Packet) (h : decode w=some p) :
    put p=w ∧ legal p=true := by
  cases hs:shape w with
  | none => simp [decode,hs] at h
  | some a =>
    by_cases good:legal a=true
    · simp [decode,hs,good] at h;subst p;exact ⟨put_shape w a hs,good⟩
    · simp [decode,hs,good] at h
theorem unique_short {a b : BitVec 23104} {p : Packet} (ha : decode a=some p) (hb : decode b=some p) :
    a=b := (put_decode a p ha).1.symm.trans (put_decode b p hb).1
end ShrincsGolfCandidate.Enum15.Full.Root20
