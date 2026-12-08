import Init.Omega
import Init.Data.BitVec.Lemmas
set_option exponentiation.threshold 24000
namespace ShrincsGolfCandidate.Enum15.Full

/-- Least significant digit first; Fin enforces the actual radix at every slot. -/
def Fields : List Nat → Type
  | [] => Unit
  | b :: bs => Fin b × Fields bs

def number : (bs : List Nat) → Fields bs → Nat
  | [], _ => 0
  | b :: bs, x => x.1.val + b * number bs x.2

def digits : (bs : List Nat) → Nat → Option (Fields bs)
  | [], v => if v = 0 then some () else none
  | b :: bs, v => if h : 0 < b then
      (digits bs (v/b)).map fun xs => (⟨v%b, Nat.mod_lt _ h⟩, xs)
    else none

theorem digits_number (bs) (x : Fields bs) : digits bs (number bs x) = some x := by
  induction bs with
  | nil => cases x; rfl
  | cons b bs ih =>
    obtain ⟨d, tail⟩ := x
    have hb := Nat.zero_lt_of_lt d.isLt
    simp [number, digits, hb, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt d.isLt,
      Nat.mod_eq_of_lt d.isLt, ih, Option.map]

theorem number_digits (bs) (v) (x : Fields bs) (h : digits bs v = some x) :
    number bs x = v := by
  induction bs generalizing v with
  | nil =>
    by_cases hv : v = 0
    · subst v; rfl
    · simp [digits, hv] at h
  | cons b bs ih =>
    by_cases hb : 0 < b
    · cases ht : digits bs (v/b) with
      | none => simp [digits, hb, ht, Option.map] at h
      | some t =>
        simp [digits, hb, ht, Option.map] at h
        have hx := Option.some.inj h
        subst x
        simp only [number, ih _ _ ht]
        exact Nat.mod_add_div v b
    · simp [digits, hb] at h

theorem number_lt (bs) (x : Fields bs) : number bs x < bs.prod := by
  induction bs with
  | nil => exact Nat.zero_lt_one
  | cons b bs ih =>
    obtain ⟨d,t⟩ := x
    have ht := ih t
    calc
      d.val + b * number bs t < b + b * number bs t := Nat.add_lt_add_right d.isLt _
      _ = b*(number bs t+1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ b*bs.prod := Nat.mul_le_mul_left _ ht

theorem digits_of_lt (bs : List Nat) (v) (hv : v < bs.prod) :
    ∃ x, digits bs v = some x := by
  induction bs generalizing v with
  | nil =>
    have vz : v=0 := by simpa using (Nat.lt_one_iff.mp (show v<1 from hv))
    subst v; exact ⟨(), rfl⟩
  | cons b bs ih =>
    have hv' : v < b * bs.prod := hv
    have hb : 0 < b := by cases b with
                           | zero => simp at hv'
                           | succ b => exact Nat.succ_pos b
    have ht := (Nat.div_lt_iff_lt_mul hb).2 (Nat.mul_comm b bs.prod ▸ hv')
    obtain ⟨t, h⟩ := ih (v/b) ht
    exact ⟨(⟨v%b, Nat.mod_lt _ hb⟩, t), by simp [digits, hb, h, Option.map]⟩

def highBases : List Nat :=
  [557441,557441,1101883,1101883] ++ List.replicate 12 141 ++ List.replicate 168 67
def rawWidth (i : Nat) : Nat :=
  if i = 12 then 94 else if 12 < i ∧ i < 141 then 122
  else if i = 144 ∨ i = 153 ∨ i = 162 ∨ i = 172 then 106 else 121
def widths : List Nat := (List.range 181).map rawWidth
def lowBases := widths.map fun w => 2^w

theorem width_sum : widths.sum = 21942 := by decide +kernel
theorem high_reserved : highBases.prod < 2^1184 := by decide +kernel
theorem high_fits : highBases.prod ≤ 2^1184 := Nat.le_of_lt high_reserved
theorem powers_prod (ws : List Nat) : (ws.map fun w => 2^w).prod = 2^ws.sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.pow_add, ih]
theorem low_prod : lowBases.prod = 2^21942 := by rw [lowBases, powers_prod, width_sum]

abbrev Parts := BitVec 2 × BitVec 21942 × BitVec 1184
def join (x : Parts) : BitVec 23128 := x.1 ++ (x.2.1 ++ x.2.2)
def split (w : BitVec 23128) : Parts :=
  let b := w.extractLsb' 0 23126
  (w.extractLsb' 23126 2, b.extractLsb' 1184 21942, b.extractLsb' 0 1184)

theorem split_join (x : Parts) : split (join x) = x := by
  obtain ⟨p,r,h⟩ := x
  simp only [split, join, BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right]
theorem join_split (w : BitVec 23128) : join (split w) = w := by
  simp only [split, join, BitVec.extractLsb'_append_extractLsb']

structure Payload where
  parity : BitVec 2
  raw : Fields lowBases
  mixed : Fields highBases

def write (p : Payload) : BitVec 23128 := join
  (p.parity, BitVec.ofNat 21942 (number lowBases p.raw), BitVec.ofNat 1184 (number highBases p.mixed))

def read (w : BitVec 23128) : Option Payload := do
  let x := split w
  let r ← digits lowBases x.2.1.toNat
  let h ← digits highBases x.2.2.toNat
  return ⟨x.1,r,h⟩

theorem raw_fits (r : Fields lowBases) : number lowBases r < 2^21942 := low_prod ▸ number_lt _ r
theorem mixed_fits (h : Fields highBases) : number highBases h < 2^1184 :=
  Nat.lt_of_lt_of_le (number_lt _ h) high_fits

theorem read_write (p : Payload) : read (write p) = some p := by
  cases p with
  | mk p r h =>
    simp [read, write, split_join, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (raw_fits r),
      Nat.mod_eq_of_lt (mixed_fits h), digits_number]

theorem write_read (w : BitVec 23128) (p : Payload) (hp : read w = some p) : write p = w := by
  cases hs : split w with
  | mk par body =>
    obtain ⟨rwv, hwv⟩ := body
    cases hr : digits lowBases rwv.toNat with
    | none => simp [read, hs, hr] at hp
    | some r =>
      cases hh : digits highBases hwv.toNat with
      | none => simp [read, hs, hr, hh] at hp
      | some h =>
        simp [read, hs, hr, hh] at hp
        subst p
        rw [write, number_digits _ _ _ hr, number_digits _ _ _ hh]
        simpa [BitVec.ofNat_toNat, hs] using join_split w

theorem canonical_iff (w : BitVec 23128) :
    (∃ p, read w = some p) ↔ (split w).2.2.toNat < highBases.prod := by
  constructor
  · rintro ⟨p,hp⟩
    rw [← write_read w p hp, write, split_join]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (mixed_fits _), number_lt]
  · intro hv
    obtain ⟨r,hr⟩ := digits_of_lt lowBases (split w).2.1.toNat (low_prod.symm ▸ (split w).2.1.isLt)
    obtain ⟨h,hh⟩ := digits_of_lt highBases (split w).2.2.toNat hv
    exact ⟨⟨(split w).1,r,h⟩, by simp [read, hr, hh]⟩

theorem unique_wire {a b : BitVec 23128} {p : Payload} (ha : read a = some p) (hb : read b = some p) :
    a = b := (write_read _ _ ha).symm.trans (write_read _ _ hb)

/-- Observable projected fields, in the same least-significant-first order as the wire. -/
def values : (bs : List Nat) → Fields bs → List Nat
  | [], _ => []
  | _ :: bs, pair => pair.1.val :: values bs pair.2

def fieldValues (p : Payload) : Nat × List Nat × List Nat :=
  (p.parity.toNat, values lowBases p.raw, values highBases p.mixed)

theorem counter_split (q : Fin 557441) (p : Fin 2) :
    (2*q.val+p.val)/2=q.val ∧ (2*q.val+p.val)%2=p.val ∧ 2*q.val+p.val<1114882 := by
  have := q.isLt; have := p.isLt; omega

end ShrincsGolfCandidate.Enum15.Full
