prelude
import Init.Data.Nat.Basic

/- Physical bit addresses; byte 0, bit 0 is the least significant wire bit.
   Enumerate only the 53 exceptional *bit positions*, prove identity everywhere else. -/
namespace SparseWire
set_option maxRecDepth 4000
inductive Src where
  | wire (i : Nat)
  | low (i : Nat)
  | zero
def eqSrc : Src → Src → Bool
  | .wire i, .wire j => decide (i=j)
  | .low i, .low j => decide (i=j)
  | .zero,.zero => true
  | _,_ => false
theorem eq_iff {a b : Src} (h : eqSrc a b=true) : a=b := by
  cases a <;> cases b <;> simp [eqSrc] at h <;> simp_all
def seq : Nat → Nat → List Nat
  | 0,_ => .nil
  | n+1,s => s::seq n (s+1)
def cat : List Nat → List Nat → List Nat
  | .nil,ys => ys
  | x::xs,ys => x::cat xs ys
def hi : Nat → Nat
  | 0 => 8*1911+7 | 1 => 8*2378+7 | 2 => 8*2845+7 | 3 => 8*3312+7 | _ => 8*3779+7
def hs := hi 0::hi 1::hi 2::hi 3::hi 4::List.nil
def touched := cat (seq 32 136) (cat hs (seq 16 (8*4226)))
def present (i : Nat) : List Nat → Bool
  | .nil => false
  | x::xs => if i=x then true else present i xs
def all (p : Nat → Bool) : List Nat → Bool
  | .nil => true
  | x::xs => p x && all p xs
theorem and_parts (a b : Bool) (h : (a && b)=true) : a=true ∧ b=true := by
  cases a <;> cases b <;> simp_all
theorem all_mem (p : Nat → Bool) (xs : List Nat) (i : Nat)
    (checks : all p xs=true) (h : present i xs=true) : p i=true := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    have both := and_parts (p x) (all p xs) checks
    cases (inferInstance : Decidable (i=x)) with
    | isTrue e => exact e.symm ▸ both.1
    | isFalse ne =>
      rw [present,if_neg ne] at h
      exact ih both.2 h
def srcE (i : Nat) : Nat :=
  if present i touched then
    if i<152 then i+5 else if i<168 then 8*4226+(i-152)
    else if i=hi 0 then 157 else if i=hi 1 then 158 else if i=hi 2 then 159
    else if i=hi 3 then 160 else if i=hi 4 then 161 else i
  else i
def srcD (i : Nat) : Src :=
  if present i touched then
    if i<141 then .low (i-136) else if i<157 then .wire (i-5)
    else if i<162 then .wire (hi (i-157)) else if i<168 then .zero
    else if present i hs then .zero else .wire (152+(i-8*4226))
  else .wire i
def zeroSlot (i : Nat) : Bool := (decide (162≤i) && decide (i<168)) || present i hs

def rightTest (i : Nat) : Bool :=
  if i<8*4226 then eqSrc (srcD (srcE i)) (.wire i) else true
def leftTest (i : Nat) : Bool :=
  match srcD i with
  | .wire u => decide (srcE u=i)
  | .low k => decide (136+k=i)
  | .zero => zeroSlot i
theorem checked_right : all rightTest touched=true := by decide
theorem checked_left : all leftTest touched=true := by decide

theorem right_index (i : Nat) (range : i<8*4226) : srcD (srcE i)=.wire i := by
  cases h : present i touched with
  | false => simp [srcE,srcD,h]
  | true =>
    have hit := all_mem rightTest touched i checked_right h
    unfold rightTest at hit
    rw [if_pos range] at hit
    exact eq_iff hit

abbrev Bits := Nat → Bool
def pack (old : Bits) : Bits := fun i => old (srcE i)
def fill (wire lows : Bits) : Bits := fun i =>
  match srcD i with
  | .wire u => wire u
  | .low k => lows k
  | .zero => false
def small (old : Bits) : Prop := ∀ i, zeroSlot i=true → old i=false
def lowBits (old : Bits) : Bits := fun k => old (136+k)

theorem pack_fill (wire lows : Bits) (i : Nat) (range : i<8*4226) :
    pack (fill wire lows) i=wire i := by
  unfold pack fill; rw [right_index i range]

theorem fill_pack (old : Bits) (honest : small old) (i : Nat) :
    fill (pack old) (lowBits old) i=old i := by
  cases h : present i touched with
  | false => simp [fill,pack,srcD,srcE,h]
  | true =>
    have hit := all_mem leftTest touched i checked_left h
    unfold leftTest at hit
    unfold fill
    cases k : srcD i with
    | wire j =>
      rw [k] at hit
      exact congrArg old (of_decide_eq_true hit)
    | low j =>
      rw [k] at hit
      exact congrArg old (of_decide_eq_true hit)
    | zero =>
      rw [k] at hit
      exact (honest i hit).symm

def boundedSource (i : Nat) : Bool := if i<8*4226 then decide (srcE i<8*4228) else true
theorem checks_bounded : all boundedSource touched=true := by decide
theorem src_bounded (i : Nat) (range : i<8*4226) : srcE i<8*4228 := by
  cases h : present i touched with
  | true =>
    have q := all_mem boundedSource touched i checks_bounded h
    unfold boundedSource at q
    rw [if_pos range] at q
    exact of_decide_eq_true q
  | false =>
    simp only [srcE,h]
    exact Nat.lt_trans range (by decide)

def lowBounded (i : Nat) : Bool := match srcD i with
  | .low k => decide (k<5)
  | _ => true
theorem checks_low : all lowBounded touched=true := by decide
theorem selectorLow {i k : Nat} (e : srcD i=.low k) : k<5 := by
  cases h : present i touched with
  | false => simp [srcD,h] at e
  | true =>
    have v := all_mem lowBounded touched i checks_low h
    unfold lowBounded at v;rw [e] at v
    exact of_decide_eq_true v

abbrev Word (width : Nat) := Fin width → Bool
def atBit {n : Nat} (x : Word n) (i : Nat) : Bool :=
  if h : i<n then x ⟨i,h⟩ else false
def E (y : Word (4228*8)) : Word (4226*8) := fun i => pack (atBit y) i.val
def D (x : Word (4226*8)) (lo : Bits) : Word (4228*8) := fun i => fill (atBit x) lo i.val
theorem E_D (x : Word (4226*8)) (lo : Bits) : E (D x lo)=x := by
  apply funext
  intro u
  change atBit (D x lo) (srcE u.val)=x u
  simp only [atBit,dif_pos (src_bounded u.val u.isLt)]
  change fill (atBit x) lo (srcE u.val)=x u
  unfold fill; rw [right_index u.val u.isLt]
  simp [atBit,u.isLt]
theorem in_right (u : Nat) (xs ys : List Nat) (h : present u ys=true) :
    present u (cat xs ys)=true := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    cases (inferInstance : Decidable (u=x)) with
    | isTrue e => simp [cat,present,e]
    | isFalse ne => simp [cat,present,ne,ih]
theorem in_seq (i s n : Nat) (lo : s≤i) (hi : i<s+n) : present i (seq n s)=true := by
  induction n generalizing s with
  | zero => exact False.elim (Nat.not_lt_of_ge lo hi)
  | succ n ih =>
    cases Nat.lt_or_eq_of_le lo with
    | inr e => cases e; simp [seq,present]
    | inl lt =>
      have h : i<(s+1)+n := by rw [Nat.succ_add]; exact hi
      have ne : ¬i=s := fun e => Nat.lt_irrefl s (e ▸ lt)
      simp [seq,present,ne,ih (s+1) lt h]
def testWireBound (i : Nat) : Bool := match srcD i with
  | .wire u => decide (u<8*4226)
  | _ => true
theorem checked_wire_bound : all testWireBound touched=true := by decide
theorem wire_bound {i u : Nat} (range : i<8*4228) (sel : srcD i=.wire u) : u<8*4226 := by
  cases h : present i touched with
  | true =>
    have ok := all_mem testWireBound touched i checked_wire_bound h
    unfold testWireBound at ok;rw [sel] at ok;exact of_decide_eq_true ok
  | false =>
    have here : srcD i=.wire i := by simp [srcD,h]
    have eq := here.symm.trans sel
    cases eq
    cases (inferInstance : Decidable (i<8*4226)) with
    | isTrue lt => exact lt
    | isFalse no =>
      have lo := Nat.le_of_not_gt no
      have hit := in_right i (seq 32 136) _ (in_right i hs _ (in_seq i (8*4226) 16 lo range))
      change present i touched=true at hit
      rw [h] at hit;cases hit

theorem D_E (y : Word (8*4228)) (lows : Bits) (sm : small (atBit y))
    (hl : ∀ k, k<5 → lows k=lowBits (atBit y) k) : D (E y) lows=y := by
  apply funext
  intro i
  have real : atBit y i.val=y i := by simp [atBit,i.isLt]
  have source := fill_pack (atBit y) sm i.val
  have eq : fill (atBit (E y)) lows i.val=fill (pack (atBit y)) (lowBits (atBit y)) i.val := by
    unfold fill
    cases sel : srcD i.val with
    | zero => rfl
    | low k => exact hl k (selectorLow sel)
    | wire u =>
      have ur := wire_bound i.isLt sel
      simp [atBit,ur,E,pack]
  exact eq.trans (source.trans real)
theorem caps : 40400000 < 2^26 ∧ 7000000 < 2^23 ∧ 40400000%32=0 ∧
    4226<4228 ∧ 168*4+684*4+514*4=5464 ∧ 3201+32=3233 ∧
    4226*4121/5024=3466 ∧ 5024*3233≤4121*4226 ∧ 508712+4701=513413 ∧ 513413≤200*4226 := by decide
set_option exponentiation.threshold 512 in
/-- Range-only pigeonhole limit. To support every possible tuple permitted by these
    range bounds, 33 bytes and at most 264 candidate counter values are insufficient.
    This is not a lower bound on arbitrary schemes or on the actual reachable tuples. -/
theorem one_scan_limit :
    4225*4121/5024 - 3201 = 264 ∧
    264*2^264 < 2^136*40400000*7000000^5 ∧
    2^136*(40400000/32)*(7000000/64)*7000000^4 ≤ 2^264 ∧
    3201+32+121+64 ≤ 4225*4121/5024 := by decide
end SparseWire
#print axioms SparseWire.checked_right
#print axioms SparseWire.checked_left
#print axioms SparseWire.right_index
#print axioms SparseWire.pack_fill
#print axioms SparseWire.fill_pack
#print axioms SparseWire.D_E
#print axioms SparseWire.E_D
#print axioms SparseWire.caps
#print axioms SparseWire.one_scan_limit
