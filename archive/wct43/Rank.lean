import Init.Data.BitVec.Lemmas
import Init.Omega

namespace ShrincsGolfCandidate.CounterRank

structure Digits where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  deriving DecidableEq

def Fits (s : Digits) : Prop := s.a<17 ∧ s.b<13 ∧ s.c<12 ∧ s.d<12 ∧ s.e<12 ∧ s.f<10
instance (s : Digits) : Decidable (Fits s) := by unfold Fits; infer_instance
def rank (s : Digits) := ((((s.a*13+s.b)*12+s.c)*12+s.d)*12+s.e)*10+s.f
def unrank (v : Nat) : Digits :=
  let t1 := v/10
  let t2 := t1/12
  let t3 := t2/12
  let t4 := t3/12
  ⟨t4/13,t4%13,t3%12,t2%12,t1%12,v%10⟩

theorem rank_bound {s : Digits} (h : Fits s) : rank s<3818880 := by
  rcases h with ⟨a,b,c,d,e,f⟩; unfold rank; omega
theorem rank_unrank (v : Nat) : rank (unrank v)=v := by
  simp only [rank,unrank]; omega
theorem unrank_fits {v : Nat} (h : v<3818880) : Fits (unrank v) := by
  simp only [Fits,unrank]; omega
theorem unrank_rank {s : Digits} (h : Fits s) : unrank (rank s)=s := by
  rcases s with ⟨a,b,c,d,e,f⟩
  change a<17 ∧ b<13 ∧ c<12 ∧ d<12 ∧ e<12 ∧ f<10 at h
  simp only [rank,unrank,Digits.mk.injEq]; omega

structure Iso (α β : Type) where
  to : α → β
  inv : β → α
  inv_to : ∀ x, inv (to x)=x
  to_inv : ∀ y, to (inv y)=y
def same (α : Type) : Iso α α := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
def cons {len : Nat} {α : Type} (w : Nat) (rest : Iso (BitVec len) α) :
    Iso (BitVec (w+len)) (BitVec w × α) where
  to := fun x => (x.extractLsb' len w, rest.to (x.extractLsb' 0 len))
  inv := fun (q,x) => q ++ rest.inv x
  inv_to := fun x => by
    change (x.extractLsb' len w ++ rest.inv (rest.to (x.extractLsb' 0 len))) = x
    rw [rest.inv_to,BitVec.extractLsb'_append_extractLsb']
  to_inv := by
    rintro ⟨q,x⟩
    simp only [BitVec.extractLsb'_append_eq_left,BitVec.extractLsb'_append_eq_right,rest.to_inv]

abbrev Prefix := BitVec 28250
abbrev Full := BitVec (8*3550)
abbrev Compact := BitVec (8*3549)
def fullFields := cons 24 (cons 24 (cons 24 (cons 24 (cons 24 (cons 30 (same Prefix))))))
def smallFields := cons 20 (cons 20 (cons 20 (cons 20 (cons 20 (cons 20 (cons 22 (same Prefix)))))))
def split30 := cons 10 (same (BitVec 20))
def split24 := cons 4 (same (BitVec 20))

def pack (y : Full) : Option Compact :=
  let (f,e,d,c,b,a,h) := fullFields.to y
  let (af,al) := split30.to a
  let (bf,bl) := split24.to b
  let (cf,cl) := split24.to c
  let (df,dl) := split24.to d
  let (ef,el) := split24.to e
  let (ff,fl) := split24.to f
  let s : Digits := ⟨af.toNat,bf.toNat,cf.toNat,df.toNat,ef.toNat,ff.toNat⟩
  if Fits s then some (smallFields.inv (fl,el,dl,cl,bl,al,BitVec.ofNat 22 (rank s),h)) else none

def expand (x : Compact) : Option Full :=
  let (fl,el,dl,cl,bl,al,r,h) := smallFields.to x
  if r.toNat<3818880 then
    let s := unrank r.toNat
    some (fullFields.inv (split24.inv (BitVec.ofNat 4 s.f,fl),
      split24.inv (BitVec.ofNat 4 s.e,el),split24.inv (BitVec.ofNat 4 s.d,dl),
      split24.inv (BitVec.ofNat 4 s.c,cl),split24.inv (BitVec.ofNat 4 s.b,bl),
      split30.inv (BitVec.ofNat 10 s.a,al),h))
  else none

/-- A proof with field variables avoids reducing 28,250 prefix bits in the kernel. -/
theorem expand_pack {y : Full} {x : Compact} (p : pack y=some x) : expand x=some y := by
  obtain ⟨ys,hy⟩ : ∃ ys, y=fullFields.inv ys := ⟨_,(fullFields.inv_to y).symm⟩
  rcases ys with ⟨f,e,d,c,b,a,h⟩; subst y
  obtain ⟨⟨af,al⟩,ha⟩ : ∃ v, a=split30.inv v := ⟨_,(split30.inv_to a).symm⟩
  obtain ⟨⟨bf,bl⟩,hb⟩ : ∃ v, b=split24.inv v := ⟨_,(split24.inv_to b).symm⟩
  obtain ⟨⟨cf,cl⟩,hc⟩ : ∃ v, c=split24.inv v := ⟨_,(split24.inv_to c).symm⟩
  obtain ⟨⟨df,dl⟩,hd⟩ : ∃ v, d=split24.inv v := ⟨_,(split24.inv_to d).symm⟩
  obtain ⟨⟨ef,el⟩,he⟩ : ∃ v, e=split24.inv v := ⟨_,(split24.inv_to e).symm⟩
  obtain ⟨⟨ff,fl⟩,hf⟩ : ∃ v, f=split24.inv v := ⟨_,(split24.inv_to f).symm⟩
  subst_vars
  simp only [pack,fullFields.to_inv,split30.to_inv,split24.to_inv] at p
  split at p
  next good =>
    have hp := rank_bound good
    have narrow : rank _ <2^22 := Nat.lt_trans hp (by decide)
    obtain rfl := Option.some.inj p
    simp only [expand,smallFields.to_inv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt narrow,
      if_pos hp,unrank_rank good,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  next => contradiction

theorem pack_expand {x : Compact} {y : Full} (p : expand x=some y) : pack y=some x := by
  obtain ⟨xs,hx⟩ : ∃ xs, x=smallFields.inv xs := ⟨_,(smallFields.inv_to x).symm⟩
  rcases xs with ⟨fl,el,dl,cl,bl,al,r,h⟩; subst x
  simp only [expand,smallFields.to_inv] at p
  split at p
  next good =>
    obtain rfl := Option.some.inj p
    have fits := unrank_fits good
    have ha : (unrank r.toNat).a<2^10 := Nat.lt_trans fits.1 (by decide)
    have hb : (unrank r.toNat).b<2^4 := Nat.lt_trans fits.2.1 (by decide)
    have hc : (unrank r.toNat).c<2^4 := Nat.lt_trans fits.2.2.1 (by decide)
    have hd : (unrank r.toNat).d<2^4 := Nat.lt_trans fits.2.2.2.1 (by decide)
    have he : (unrank r.toNat).e<2^4 := Nat.lt_trans fits.2.2.2.2.1 (by decide)
    have hf : (unrank r.toNat).f<2^4 := Nat.lt_trans fits.2.2.2.2.2 (by decide)
    simp only [pack,fullFields.to_inv,split30.to_inv,split24.to_inv,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt hd,
      Nat.mod_eq_of_lt he,Nat.mod_eq_of_lt hf,if_pos fits]
    change some (smallFields.inv (fl,el,dl,cl,bl,al,BitVec.ofNat 22 (rank (unrank r.toNat)),h)) = _
    rw [rank_unrank,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  next => contradiction

theorem packed_iff {y : Full} {x : Compact} : pack y=some x ↔ expand x=some y :=
  ⟨expand_pack,pack_expand⟩
theorem no_alias {x x' : Compact} {y : Full} (a : expand x=some y) (b : expand x'=some y) : x=x' :=
  Option.some.inj ((pack_expand a).symm.trans (pack_expand b))
theorem filtered_never_verifies_as {y : Full} (h : pack y=none) (x : Compact) : expand x≠some y := by
  intro hx; have eq := pack_expand hx; rw [h] at eq; contradiction

end ShrincsGolfCandidate.CounterRank
