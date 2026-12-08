prelude
import FieldBits

namespace FixedSumFraming
open FixedSumFields

def zeros : (n : Nat) → Bits n
  | 0 => .nil
  | n+1 => .bit false (zeros n)
def fromNat : (n : Nat) → Nat → Bits n
  | 0, _ => .nil
  | n+1, v => .bit (decide (v%2=1)) (fromNat n (v/2))
def number {n : Nat} : Bits n → Nat
  | .nil => 0
  | .bit b rest => (if b then 1 else 0)+2*number rest

inductive Tag where
  | nonce | digest | wprf | step | wpub | xnode | fprf | fleaf | fnode | fjoin
def value : Tag → Nat
  | .nonce => 1 | .digest => 2 | .wprf => 3 | .step => 4 | .wpub => 5 | .xnode => 6
  | .fprf => 7 | .fleaf => 8 | .fnode => 9 | .fjoin => 10
def readTag (b : Bits 8) : Option Tag :=
  match number b with
  | 1 => some .nonce | 2 => some .digest | 3 => some .wprf | 4 => some .step
  | 5 => some .wpub | 6 => some .xnode | 7 => some .fprf | 8 => some .fleaf
  | 9 => some .fnode | 10 => some .fjoin | _ => none

theorem tag_roundtrip (t : Tag) : readTag (fromNat 8 (value t))=some t := by cases t <;> rfl

structure Header where
  tag : Bits 8
  layer : Bits 8
  stepOrHeight : Bits 16
  index : Bits 32
  tree : Bits 64

def header (h : Header) : Bits 128 :=
  join h.tag (join h.layer (join h.stepOrHeight (join h.index h.tree)))
def readHeader (b : Bits 128) : Header :=
  let a := split 8 (m:=120) b
  let c := split 8 (m:=112) a.2
  let d := split 16 (m:=96) c.2
  let e := split 32 (m:=64) d.2
  ⟨a.1,c.1,d.1,e.1,e.2⟩

theorem header_roundtrip (h : Header) : readHeader (header h)=h := by
  cases h with
  | mk t l s i k => simp only [readHeader,header,split_join]

theorem join_injective {n m : Nat} {x y : Bits n} {a b : Bits m} (h : join x a=join y b) :
    x=y ∧ a=b := by
  have pair := congrArg (split n (m:=m)) h
  rw [split_join,split_join] at pair
  exact ⟨congrArg Prod.fst pair,congrArg Prod.snd pair⟩

theorem header_payload_unique {n : Nat} {h k : Header} {p q : Bits n}
    (same : join (header h) p=join (header k) q) : h=k ∧ p=q := by
  have separated := join_injective same
  have head := congrArg readHeader separated.1
  rw [header_roundtrip,header_roundtrip] at head
  exact ⟨head,separated.2⟩

def packet {n : Nat} (z : Nat) (h : Header) (p : Bits n) : Bits ((z+n)+128) :=
  join (header h) (join p (zeros z))

theorem padded_unique {n z : Nat} {h k : Header} {p q : Bits n}
    (same : packet z h p=packet z k q) : h=k ∧ p=q := by
  have parts := header_payload_unique same
  exact ⟨parts.1,(join_injective parts.2).1⟩

def msgHeader (t : Tag) : Header := ⟨fromNat 8 (value t),zeros 8,zeros 16,zeros 32,zeros 64⟩
def digestRequest (pk R : Bits 128) (message : Bits 256) : Bits 1024 :=
  packet 384 (msgHeader .digest) (join pk (join R message))
def nonceRequest (seed message : Bits 256) : Bits 1024 :=
  packet 384 (msgHeader .nonce) (join seed message)

theorem digest_unique {pk pk' R R' : Bits 128} {m m' : Bits 256}
    (same : digestRequest pk R m=digestRequest pk' R' m') : pk=pk' ∧ R=R' ∧ m=m' := by
  have parts := join_injective (padded_unique same).2
  exact ⟨parts.1,join_injective parts.2⟩

theorem nonce_unique {s s' m m' : Bits 256}
    (same : nonceRequest s m=nonceRequest s' m') : s=s' ∧ m=m' :=
  join_injective (padded_unique same).2

/-- Covers all private frames sharing a raw byte length: the 32 bytes after
    the header fix one full seed, irrespective of the fields of that header. -/
theorem seed_slot {n : Nat} {a b : Header} {s t : Bits 256} {x y : Bits n}
    (same : join (header a) (join s x)=join (header b) (join t y)) : s=t :=
  (join_injective (header_payload_unique same).2).1

theorem distinct_digest_nonce (s m : Bits 256) (pk R : Bits 128) (m' : Bits 256) :
    nonceRequest s m ≠ digestRequest pk R m' := by
  intro h
  have e := (header_payload_unique h).1
  have et := congrArg (fun x => readTag x.tag) e
  change some Tag.nonce=some Tag.digest at et
  cases et

end FixedSumFraming
#print axioms FixedSumFraming.header_roundtrip
#print axioms FixedSumFraming.padded_unique
#print axioms FixedSumFraming.digest_unique
#print axioms FixedSumFraming.nonce_unique
#print axioms FixedSumFraming.seed_slot
#print axioms FixedSumFraming.distinct_digest_nonce
