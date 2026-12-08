import Init.Data.BitVec.Lemmas
import Init.Omega

namespace ShrincsGolfCandidate.BgsCompact190

structure High where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  deriving DecidableEq

def Fits (x : High) : Prop := x.a<31 ∧ x.b<9 ∧ x.c<9 ∧ x.d<8 ∧ x.e<6
instance (x : High) : Decidable (Fits x) := by unfold Fits; infer_instance

def rank (x : High) := (((x.a*9+x.b)*9+x.c)*8+x.d)*6+x.e
def unrank (z : Nat) : High :=
  let q := z/6
  let u := q/8
  let v := u/9
  ⟨v/9,v%9,u%9,q%8,z%6⟩

theorem rank_bound {x : High} (hf : Fits x) : rank x < 120528 := by
  rcases hf with ⟨ha,hb,hc,hd,he⟩; unfold rank; omega
theorem unrank_fits {z : Nat} (h : z < 120528) : Fits (unrank z) := by
  simp only [Fits,unrank]; omega
theorem rank_unrank (z : Nat) : rank (unrank z) = z := by
  simp only [rank,unrank]; omega
theorem unrank_rank {x : High} (hf : Fits x) : unrank (rank x) = x := by
  rcases x with ⟨a,b,c,d,e⟩
  change a<31 ∧ b<9 ∧ c<9 ∧ d<8 ∧ e<6 at hf
  simp only [unrank,rank,High.mk.injEq]; omega

structure Iso (α β : Type) where
  to : α → β
  inv : β → α
  inv_to : ∀ a, inv (to a) = a
  to_inv : ∀ b, to (inv b) = b
def same (α : Type) : Iso α α := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
def cons {n : Nat} {α : Type} (w : Nat) (i : Iso (BitVec n) α) :
    Iso (BitVec (w+n)) (BitVec w × α) where
  to x := (x.extractLsb' n w,i.to (x.extractLsb' 0 n))
  inv | (h,t) => h ++ i.inv t
  inv_to x := by
    change (x.extractLsb' n w ++ i.inv (i.to (x.extractLsb' 0 n))) = x
    rw [i.inv_to,BitVec.extractLsb'_append_extractLsb']
  to_inv := by rintro ⟨h,t⟩; simp only [BitVec.extractLsb'_append_eq_left,BitVec.extractLsb'_append_eq_right,i.to_inv]

abbrev Common := BitVec 23735
abbrev Full := BitVec (8*2982)
abbrev Short := BitVec (8*2981)
def headParts := cons 1 (same Common)
def fullFields := cons 5 (cons 19 (cons 5 (cons 19 (cons 4 (cons 19 (cons 4 (cons 19 (cons 7 (cons 19 headParts)))))))))
def smallFields := cons 17 (cons 19 (cons 19 (cons 19 (cons 19 (cons 19 headParts)))))
def pack (x : Full) : Option Short :=
  let (e,el,d,dl,c,cl,b,bl,a,al,pad,head) := fullFields.to x
  let hi : High := ⟨a.toNat,b.toNat,c.toNat,d.toNat,e.toNat⟩
  if pad=0 ∧ Fits hi then some (smallFields.inv (BitVec.ofNat 17 (rank hi),el,dl,cl,bl,al,0,head)) else none
def expand (x : Short) : Option Full :=
  let (r,el,dl,cl,bl,al,pad,head) := smallFields.to x
  let h := unrank r.toNat
  if pad=0 ∧ r.toNat<120528 then
    some (fullFields.inv (BitVec.ofNat 5 h.e,el,BitVec.ofNat 5 h.d,dl,BitVec.ofNat 4 h.c,cl,
      BitVec.ofNat 4 h.b,bl,BitVec.ofNat 7 h.a,al,0,head))
  else none

theorem expand_packed {x : Full} {y : Short} (p : pack x = some y) : expand y = some x := by
  obtain ⟨⟨e,el,d,dl,c,cl,b,bl,a,al,pad,head⟩,rfl⟩ : ∃ t, x=fullFields.inv t :=
    ⟨_,(fullFields.inv_to x).symm⟩
  simp only [pack,fullFields.to_inv] at p
  split at p
  next h =>
    obtain ⟨rfl,hf⟩ := h
    have hr := rank_bound hf
    have hn : rank _ < 2^17 := Nat.lt_trans hr (by decide)
    obtain rfl := Option.some.inj p
    simp only [expand,smallFields.to_inv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn,true_and,hr,
      if_true,unrank_rank hf,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  next => contradiction

theorem pack_expanded {x : Short} {y : Full} (p : expand x = some y) : pack y = some x := by
  obtain ⟨⟨r,el,dl,cl,bl,al,pad,head⟩,rfl⟩ : ∃ t, x=smallFields.inv t :=
    ⟨_,(smallFields.inv_to x).symm⟩
  simp only [expand,smallFields.to_inv] at p
  split at p
  next h =>
    obtain ⟨rfl,hr⟩ := h
    obtain rfl := Option.some.inj p
    have hf := unrank_fits hr
    have ha : (unrank r.toNat).a < 2^7 := Nat.lt_trans hf.1 (by decide)
    have hb : (unrank r.toNat).b < 2^4 := Nat.lt_trans hf.2.1 (by decide)
    have hc : (unrank r.toNat).c < 2^4 := Nat.lt_trans hf.2.2.1 (by decide)
    have hd : (unrank r.toNat).d < 2^5 := Nat.lt_trans hf.2.2.2.1 (by decide)
    have he : (unrank r.toNat).e < 2^5 := Nat.lt_trans hf.2.2.2.2 (by decide)
    simp only [pack,fullFields.to_inv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,
      Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt hd,Nat.mod_eq_of_lt he,true_and,hf,if_true]
    change some (smallFields.inv (BitVec.ofNat 17 (rank (unrank r.toNat)),el,dl,cl,bl,al,0,head)) = _
    rw [rank_unrank,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  next => contradiction

theorem canonical {x : Full} {y : Short} : pack x = some y ↔ expand y = some x :=
  ⟨expand_packed,pack_expanded⟩
theorem accepted_encoding_unique {s t : Short} {x : Full} (h : expand s=some x)
    (j : expand t=some x) : s=t := Option.some.inj ((pack_expanded h).symm.trans (pack_expanded j))

end ShrincsGolfCandidate.BgsCompact190
