prelude
import Init.Data.Nat.Basic
set_option exponentiation.threshold 512
namespace PackedFirst

/-- Fuel counts attempts, including the successful attempt. -/
def scan (good : Nat → Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | n+1, start => if good start then some start else scan good n (start+1)

theorem minimal (good : Nat → Bool) (n start v : Nat) (h : scan good n start = some v) :
    start ≤ v ∧ good v = true ∧ ∀ j, start ≤ j → j < v → good j = false := by
  induction n generalizing start with
  | zero => cases h
  | succ n ih =>
    cases hs : good start with
    | true =>
      rw [scan, hs] at h
      have eq : start=v := Option.some.inj h
      cases eq
      exact ⟨Nat.le_refl _, hs, fun j lo hi => False.elim (Nat.not_lt_of_ge lo hi)⟩
    | false =>
      rw [scan, hs] at h
      have t := ih (start+1) h
      have neg (j : Nat) (lo : start ≤ j) (hi : j<v) : good j=false := by
        cases Nat.lt_or_eq_of_le lo with
        | inl lt => exact t.2.2 j lt hi
        | inr eq => exact eq ▸ hs
      exact ⟨Nat.le_of_succ_le t.1,t.2.1,neg⟩

theorem finds (good : Nat → Bool) (n start v : Nat) (lo : start≤v) (hi : v<start+n)
    (yes : good v=true) (earlier : ∀ j, start≤j → j<v → good j=false) :
    scan good n start=some v := by
  induction n generalizing start with
  | zero => exact False.elim (Nat.not_lt_of_ge lo hi)
  | succ n ih =>
    cases Nat.lt_or_eq_of_le lo with
    | inr eq => cases eq; simp [scan,yes]
    | inl lt =>
      have no := earlier start (Nat.le_refl _) lt
      have hi' : v<(start+1)+n := by rw [Nat.succ_add]; exact hi
      have inner := ih (start+1) lt hi' (fun j l h => earlier j (Nat.le_of_succ_le l) h)
      rw [scan,no]; exact inner

/-- The first global success is the first success in *any* subinterval that contains it.
    Later successful counters in the bucket are immaterial. No distribution assumption. -/
theorem recover (good : Nat → Bool) (cut v b width : Nat)
    (ok : scan good cut 0=some v) (low : b≤v) (high : v<b+width) :
    scan good width b=some v := by
  have h := minimal good cut 0 v ok
  exact finds good width b v low high h.2.1 (fun j _ l => h.2.2 j (Nat.zero_le _) l)

theorem recover_parts (good : Nat → Bool) (cut high low w : Nat)
    (ok : scan good cut 0=some (w*high+low)) (small : low<w) :
    scan good w (w*high)=some (w*high+low) :=
  recover good cut _ _ _ ok (Nat.le_add_right _ _) (Nat.add_lt_add_left small _)

theorem thresholds : 41026688 < 2^26 ∧ 7000000 < 2^23 ∧
    41026688 % 32=0 ∧ 7000000 % 64=0 := by decide
theorem header_and_nodes : 134+21+17+4*23=33*8 ∧
    8*15*16+(5*20+43)*16=4208 ∧ 33+4208=4241 ∧ 4241<4243 := by decide
/-- Full counter value packing without public recovery still needs at least 273 bits. -/
theorem no_plain_34_byte_header : 2^272 < 2^134*41026688*7000000^5 ∧
    2^134*41026688*7000000^5 ≤ 2^273 := by decide
theorem bounds : 1+123+5*(1+600+6)+43=3202 ∧ 32+123+64=219 ∧
    3202+219=3421 ∧ (4241*4121)/5024=3478 ∧ 5024*3421≤4121*4241 ∧
    92703+130*219=121173 ∧ 508712+121173=629885 ∧ 629885≤4241*200 := by decide
end PackedFirst
#print axioms PackedFirst.minimal
#print axioms PackedFirst.recover_parts
#print axioms PackedFirst.no_plain_34_byte_header
#print axioms PackedFirst.bounds
