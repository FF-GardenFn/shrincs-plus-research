import ShrincsGolfCandidate.CounterRank.Rank
import Init.Omega

namespace ShrincsGolfCandidate.Window42
open ShrincsGolfCandidate.CounterRank (Digits Iso cons same Full Prefix fullFields)
abbrev Small := BitVec (8*3450)
abbrev Residue := BitVec 3
abbrev Residues := Residue × Residue × Residue × Residue × Residue × Residue

def fits (s : Digits) := s.a<702 ∧ s.b<153 ∧ s.c<153 ∧ s.d<153 ∧ s.e<153 ∧ s.f<153
instance (s : Digits) : Decidable (fits s) := by unfold fits; infer_instance
def rank (s : Digits) := ((((s.a*153+s.b)*153+s.c)*153+s.d)*153+s.e)*153+s.f
def unrank (n : Nat) : Digits :=
  let b := n/153; let c := b/153; let d := c/153; let e := d/153
  ⟨e/153,e%153,d%153,c%153,b%153,n%153⟩
def cap := 58856477467086

theorem rank_lt {s : Digits} (h : fits s) : rank s<cap := by
  rcases h with ⟨a,b,c,d,e,f⟩; unfold rank cap; omega
theorem rank_unrank (n : Nat) : rank (unrank n)=n := by simp only [rank,unrank]; omega
theorem fits_unrank {n : Nat} (h : n<cap) : fits (unrank n) := by
  unfold cap at h; simp only [fits,unrank]; omega
theorem unrank_rank {s : Digits} (h : fits s) : unrank (rank s)=s := by
  rcases s with ⟨a,b,c,d,e,f⟩
  change a<702 ∧ b<153 ∧ c<153 ∧ d<153 ∧ e<153 ∧ f<153 at h
  simp only [rank,unrank,Digits.mk.injEq]; omega

def fields := cons 13 (cons 13 (cons 13 (cons 13 (cons 13 (cons 13 (cons 46 (same Prefix)))))))
def partF := cons 12 (cons 13 (same Residue))
def partH := cons 8 (cons 13 (same Residue))

def encode (y : Full) : Option (Small × Residues) :=
  let (f,e,d,c,b,a,h) := fullFields.to y
  let (ah,am,al) := partF.to a; let (bh,bm,bl) := partH.to b
  let (ch,cm,cl) := partH.to c; let (dh,dm,dl) := partH.to d
  let (eh,em,el) := partH.to e; let (fh,fm,fl) := partH.to f
  let s : Digits := ⟨ah.toNat,bh.toNat,ch.toNat,dh.toNat,eh.toNat,fh.toNat⟩
  if fits s then some (fields.inv (fm,em,dm,cm,bm,am,BitVec.ofNat 46 (rank s),h),(al,bl,cl,dl,el,fl)) else none

def restore (x : Small) (lo : Residues) : Option Full :=
  let (fm,em,dm,cm,bm,am,r,h) := fields.to x
  let (al,bl,cl,dl,el,fl) := lo
  if r.toNat<cap then
    let s := unrank r.toNat
    some (fullFields.inv (partH.inv (BitVec.ofNat 8 s.f,fm,fl),partH.inv (BitVec.ofNat 8 s.e,em,el),
      partH.inv (BitVec.ofNat 8 s.d,dm,dl),partH.inv (BitVec.ofNat 8 s.c,cm,cl),
      partH.inv (BitVec.ofNat 8 s.b,bm,bl),partF.inv (BitVec.ofNat 12 s.a,am,al),h))
  else none

theorem restore_encode {y : Full} {x : Small} {lo : Residues} (p : encode y=some (x,lo)) :
    restore x lo=some y := by
  obtain ⟨ys,hy⟩ : ∃ ys,y=fullFields.inv ys := ⟨_,(fullFields.inv_to y).symm⟩
  rcases ys with ⟨f,e,d,c,b,a,h⟩; subst y
  obtain ⟨⟨af,am,al⟩,ha⟩ : ∃ v,a=partF.inv v := ⟨_,(partF.inv_to a).symm⟩
  obtain ⟨⟨bf,bm,bl⟩,hb⟩ : ∃ v,b=partH.inv v := ⟨_,(partH.inv_to b).symm⟩
  obtain ⟨⟨cf,cm,cl⟩,hc⟩ : ∃ v,c=partH.inv v := ⟨_,(partH.inv_to c).symm⟩
  obtain ⟨⟨df,dm,dl⟩,hd⟩ : ∃ v,d=partH.inv v := ⟨_,(partH.inv_to d).symm⟩
  obtain ⟨⟨ef,em,el⟩,he⟩ : ∃ v,e=partH.inv v := ⟨_,(partH.inv_to e).symm⟩
  obtain ⟨⟨ff,fm,fl⟩,hf⟩ : ∃ v,f=partH.inv v := ⟨_,(partH.inv_to f).symm⟩
  subst_vars
  simp only [encode,fullFields.to_inv,partF.to_inv,partH.to_inv] at p
  split at p
  next good =>
    have hr := rank_lt good
    have hw : rank _ < 2^46 := Nat.lt_trans hr (by decide)
    cases Option.some.inj p
    simp only [restore,fields.to_inv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hw,if_pos hr,unrank_rank good,
      BitVec.ofNat_toNat,BitVec.setWidth_eq]
  next => contradiction

theorem encode_restore {x : Small} {lo : Residues} {y : Full} (p : restore x lo=some y) :
    encode y=some (x,lo) := by
  obtain ⟨xs,hx⟩ : ∃ xs,x=fields.inv xs := ⟨_,(fields.inv_to x).symm⟩
  rcases xs with ⟨fm,em,dm,cm,bm,am,r,h⟩; subst x
  rcases lo with ⟨al,bl,cl,dl,el,fl⟩
  simp only [restore,fields.to_inv] at p
  split at p
  next good =>
    obtain rfl := Option.some.inj p
    have fit := fits_unrank good
    have ha : (unrank r.toNat).a<2^12 := Nat.lt_trans fit.1 (by decide)
    have hb : (unrank r.toNat).b<2^8 := Nat.lt_trans fit.2.1 (by decide)
    have hc : (unrank r.toNat).c<2^8 := Nat.lt_trans fit.2.2.1 (by decide)
    have hd : (unrank r.toNat).d<2^8 := Nat.lt_trans fit.2.2.2.1 (by decide)
    have he : (unrank r.toNat).e<2^8 := Nat.lt_trans fit.2.2.2.2.1 (by decide)
    have hf : (unrank r.toNat).f<2^8 := Nat.lt_trans fit.2.2.2.2.2 (by decide)
    simp only [encode,fullFields.to_inv,partH.to_inv,partF.to_inv,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt hd,Nat.mod_eq_of_lt he,
      Nat.mod_eq_of_lt hf,if_pos fit]
    change some (fields.inv (fm,em,dm,cm,bm,am,BitVec.ofNat 46 (rank (unrank r.toNat)),h),_) = _
    rw [rank_unrank,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  next => contradiction

def pack (y : Full) := (encode y).map Prod.fst

theorem repacks {x : Small} {lo : Residues} {y : Full} (p : restore x lo=some y) :
    pack y=some x := by rw [pack,encode_restore p]; rfl

theorem collision_free_lift {x x' : Small} {lo lo' : Residues} {y : Full}
    (p : restore x lo=some y) (q : restore x' lo'=some y) : x=x' ∧ lo=lo' :=
  Prod.mk.inj (Option.some.inj ((encode_restore p).symm.trans (encode_restore q)))

/-- If a legacy signing response is filtered out, no compact forgery can lift to that response. -/
theorem filtered {y : Full} (h : pack y=none) (x : Small) (lo : Residues) : restore x lo≠some y := by
  intro yes; have q := repacks yes; rw [h] at q; contradiction

end ShrincsGolfCandidate.Window42
