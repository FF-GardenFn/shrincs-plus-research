import ShrincsGolfCandidate.SparseJoint.Capacity
import Init.Data.BitVec.Lemmas
namespace ShrincsGolfCandidate.SparseJoint

structure Iso (A B : Type) where
  to : A → B
  inv : B → A
  inv_to : ∀ x, inv (to x)=x
  to_inv : ∀ x, to (inv x)=x
def same (A : Type) : Iso A A := ⟨id,id,fun _=>rfl,fun _=>rfl⟩
def chunk {n : Nat} {A : Type} (w : Nat) (i : Iso (BitVec n) A) :
    Iso (BitVec (w+n)) (BitVec w × A) where
  to x := (x.extractLsb' n w,i.to (x.extractLsb' 0 n))
  inv | (h,t) => h ++ i.inv t
  inv_to x := by
    change x.extractLsb' n w ++ i.inv (i.to (x.extractLsb' 0 n))=x
    rw [i.inv_to,BitVec.extractLsb'_append_extractLsb']
  to_inv := by rintro ⟨h,t⟩;simp only [BitVec.extractLsb'_append_eq_left,BitVec.extractLsb'_append_eq_right,i.to_inv]

abbrev Auth := BitVec 23306
abbrev Full := BitVec (8*2928)
abbrev Compact := BitVec (8*2927)
def full := chunk 2 (chunk 22 (chunk 23 (chunk 23 (chunk 23 (chunk 25 (same Auth))))))
def short := chunk 110 (same Auth)
def groups (f : BitVec 25) (a b c : BitVec 23) (d : BitVec 22) : Groups :=
  ⟨f.toNat,⟨a.toNat,b.toNat,c.toNat,d.toNat⟩⟩
def writeFull (p : Auth) (g : Groups) : Full :=
  full.inv (0#2,BitVec.ofNat 22 g.x.d,BitVec.ofNat 23 g.x.c,BitVec.ofNat 23 g.x.b,
    BitVec.ofNat 23 g.x.a,BitVec.ofNat 25 g.f,p)
def writeShort (p : Auth) (n : Nat) : Compact := short.inv (BitVec.ofNat 110 n,p)
def pack (w : Full) : Option Compact :=
  let (pad,d,c,b,a,f,p):=full.to w
  if pad=0#2 then (encodeCounters (groups f a b c d)).map (writeShort p) else none
def expand (w : Compact) : Option Full :=
  let (r,p):=short.to w
  (decodeCounters r.toNat).map (writeFull p)

theorem groups_written {g : Groups} (h : Raw g) :
    groups (BitVec.ofNat 25 g.f) (BitVec.ofNat 23 g.x.a) (BitVec.ofNat 23 g.x.b)
      (BitVec.ofNat 23 g.x.c) (BitVec.ofNat 22 g.x.d)=g := by
  obtain ⟨f,a,b,c,d⟩:=h
  simp only [groups,BitVec.toNat_ofNat,Nat.mod_eq_of_lt f,Nat.mod_eq_of_lt a,
    Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt d]
theorem pack_written (p : Auth) {g : Groups} (h : Raw g) :
    pack (writeFull p g)=(encodeCounters g).map (writeShort p) := by
  simp [pack,writeFull,full.to_inv,groups_written h]
theorem expands_packed {w : Full} {z : Compact} (h : pack w=some z) : expand z=some w := by
  obtain ⟨⟨pad,d,c,b,a,f,p⟩,rfl⟩ : ∃ raw,w=full.inv raw := ⟨_,(full.inv_to w).symm⟩
  by_cases ep : pad=0#2
  · subst pad
    cases e : encodeCounters (groups f a b c d) with
    | none => simp [pack,full.to_inv,e] at h
    | some n =>
      simp [pack,full.to_inv,e] at h
      subst z
      have hf:=encoded_fits e
      simp only [expand,writeShort,short.to_inv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hf,decode_encode e,
        Option.map_some,writeFull,groups,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · simp [pack,full.to_inv,ep] at h
theorem repacks_expanded {w : Full} {z : Compact} (h : expand z=some w) : pack w=some z := by
  obtain ⟨⟨r,p⟩,rfl⟩ : ∃ raw,z=short.inv raw := ⟨_,(short.inv_to z).symm⟩
  cases e : decodeCounters r.toNat with
  | none => simp [expand,short.to_inv,e] at h
  | some g =>
    simp [expand,short.to_inv,e] at h
    subst w
    rw [pack_written _ (decoded_raw e),encode_decode e]
    simp only [Option.map_some,writeShort,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem partial_inverse {w : Full} {z : Compact} : pack w=some z ↔ expand z=some w :=
  ⟨expands_packed,repacks_expanded⟩
theorem unique_compact {x y : Compact} {w : Full} (hx : expand x=some w) (hy : expand y=some w) : x=y :=
  Option.some.inj ((repacks_expanded hx).symm.trans (repacks_expanded hy))
theorem withheld_is_unreachable {w : Full} (h : pack w=none) (z : Compact) : expand z≠some w := by
  intro e;have f:=repacks_expanded e;rw [h] at f;cases f

end ShrincsGolfCandidate.SparseJoint
