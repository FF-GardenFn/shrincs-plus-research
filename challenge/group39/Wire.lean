import ShrincsGolfCandidate.Joint39.Wire
import Init.Data.BitVec.Lemmas

namespace ShrincsGolfCandidate.Group39
open ShrincsGolfCandidate.Joint39

abbrev BV := BitVec
abbrev Long := BV (8*3312)
abbrev Short := BV (8*3307)
abbrev Slots := BV 26240

structure Iso (α β : Type) where
  to : α → β
  inv : β → α
  inv_to : ∀ x, inv (to x) = x
  to_inv : ∀ y, to (inv y) = y
def same (α) : Iso α α := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
def cons {n : Nat} {α} (w : Nat) (rest : Iso (BV n) α) : Iso (BV (w+n)) (BV w × α) where
  to x := (x.extractLsb' n w, rest.to (x.extractLsb' 0 n))
  inv | (h,t) => h ++ rest.inv t
  inv_to x := by
    change (x.extractLsb' n w ++ rest.inv (rest.to (x.extractLsb' 0 n))) = x
    rw [rest.inv_to,BitVec.extractLsb'_append_extractLsb']
  to_inv := by rintro ⟨h,t⟩; simp only [BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right, rest.to_inv]

def oldFields := cons 2 (cons 137 (cons 4 (cons 13 (cons 6 (cons 4 (cons 13 (cons 6
  (cons 4 (cons 13 (cons 6 (cons 4 (cons 13 (cons 6 (cons 17 (cons 8 (same Slots))))))))))))))))
def newFields := cons 137 (cons 10 (cons 13 (cons 13 (cons 13 (cons 13 (cons 17 (same Slots)))))))
def nibs := cons 4 (cons 4 (cons 4 (same (BV 4))))

theorem alphabet_word_fits {z : Nat} (h : z ∈ alphabet) : z < 65536 := by
  obtain ⟨a,b,c,d,hd,hw,rfl⟩ := mem_eligible h
  unfold word; omega

def putHigh (h : BV 16) : Option (BV 10) :=
  if h.toNat ∈ alphabet then some (BitVec.ofNat 10 (rank h.toNat)) else none
def getHigh (r : BV 10) : Option (BV 16) := (unrank r.toNat).map (BitVec.ofNat 16)

theorem get_put_high {h : BV 16} {r : BV 10} (hp : putHigh h = some r) : getHigh r = some h := by
  unfold putHigh at hp
  split at hp
  next hm =>
    cases hp
    have hb := List.idxOf_lt_length_of_mem hm
    change rank h.toNat < alphabet.length at hb; rw [alphabet_size] at hb
    have hr : rank h.toNat < 2^10 := by omega
    simp only [getHigh,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hr,decode_rank hm,Option.map_some,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  next => contradiction

theorem put_get_high {h : BV 16} {r : BV 10} (hg : getHigh r = some h) : putHigh h = some r := by
  cases hu : unrank r.toNat with
  | none => simp [getHigh,hu] at hg
  | some v =>
    have hm : v ∈ alphabet := by
      obtain ⟨hi,e⟩ := List.getElem?_eq_some_iff.mp hu
      exact e ▸ List.getElem_mem hi
    have hv : v < 2^16 := alphabet_word_fits hm
    have he : h=BitVec.ofNat 16 v := by simpa [getHigh,hu,eq_comm] using hg
    rw [he]
    simp only [putHigh,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hv,if_pos hm,rank_decode hu,BitVec.ofNat_toNat,BitVec.setWidth_eq]

abbrev Residues := BV 6 × BV 6 × BV 6 × BV 6 × BV 8
def residues (old : Long) : Residues :=
  let (_,_,_,_,dl,_,_,cl,_,_,bl,_,_,al,_,ml,_) := oldFields.to old
  (dl,cl,bl,al,ml)
def pack (old : Long) : Option Short :=
  let (pad,hi,dh,dm,_,ch,cm,_,bh,bm,_,ah,am,_,mh,_,slots) := oldFields.to old
  if pad ≠ 0 then none else
  (putHigh (nibs.inv (dh,ch,bh,ah))).map fun rank => newFields.inv (hi,rank,dm,cm,bm,am,mh,slots)
def restore (sig : Short) (res : Residues) : Option Long :=
  let (hi,r,dm,cm,bm,am,mh,slots) := newFields.to sig
  let (dl,cl,bl,al,ml) := res
  (getHigh r).map fun z =>
    let (dh,ch,bh,ah) := nibs.to z
    oldFields.inv (0,hi,dh,dm,dl,ch,cm,cl,bh,bm,bl,ah,am,al,mh,ml,slots)

/-- Packing loses only the five residues: supplying the original trial residues
recovers every byte of an encodable parent signature. -/
theorem restore_packed {old : Long} {sig : Short} (hp : pack old = some sig) :
    restore sig (residues old) = some old := by
  obtain ⟨⟨pad,hi,dh,dm,dl,ch,cm,cl,bh,bm,bl,ah,am,al,mh,ml,slots⟩,rfl⟩ :
      ∃ t, old=oldFields.inv t := ⟨_,(oldFields.inv_to old).symm⟩
  simp only [pack,oldFields.to_inv] at hp
  by_cases hz : pad=0
  · subst pad
    cases hh : putHigh (nibs.inv (dh,ch,bh,ah)) with
    | none => simp [hh] at hp
    | some r =>
      simp only [ne_eq,not_true_eq_false,if_false,hh,Option.map_some,Option.some.injEq] at hp
      subst sig
      simp only [restore,residues,oldFields.to_inv,newFields.to_inv,get_put_high hh,Option.map_some,nibs.to_inv]
  · rw [if_pos hz] at hp
    contradiction

/-- Any valid expansion, including one selected adaptively from hash answers,
repacks to the same wire. No minimality of the supplied residues is required. -/
theorem repack_restored {sig : Short} {res : Residues} {old : Long}
    (hg : restore sig res = some old) : pack old = some sig := by
  obtain ⟨⟨hi,r,dm,cm,bm,am,mh,slots⟩,rfl⟩ :
      ∃ t, sig=newFields.inv t := ⟨_,(newFields.inv_to sig).symm⟩
  rcases res with ⟨dl,cl,bl,al,ml⟩
  cases hh : getHigh r with
  | none => simp [restore,newFields.to_inv,hh] at hg
  | some z =>
    obtain ⟨⟨dh,ch,bh,ah⟩,rfl⟩ : ∃ t, z=nibs.inv t := ⟨_,(nibs.inv_to z).symm⟩
    simp only [restore,newFields.to_inv,hh,Option.map_some,nibs.to_inv,Option.some.injEq] at hg
    subst old
    simp [pack,oldFields.to_inv,put_get_high hh]

theorem raw_sizes : 26240+137+10+4*13+17=8*3307 ∧ 2185+255+4*63=2692 ∧
    2692 ≤ 4121*3307/5024 ∧ 565407 ≤ 200*3307 := by decide

end ShrincsGolfCandidate.Group39
