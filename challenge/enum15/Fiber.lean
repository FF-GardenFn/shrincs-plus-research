import Init.Data.BitVec.Lemmas
import Init.Omega

namespace ShrincsGolfCandidate.Enum15

abbrev Answer := BitVec 256
abbrev Carry := BitVec 15
abbrev Mid := BitVec 121
abbrev High := BitVec 120
abbrev Parts := High × Mid × Carry

def join (p : Parts) : Answer := p.1 ++ (p.2.1 ++ p.2.2)
def split (a : Answer) : Parts :=
  let lo := a.extractLsb' 0 136
  (a.extractLsb' 136 120, lo.extractLsb' 15 121, lo.extractLsb' 0 15)
@[simp] theorem split_join (p : Parts) : split (join p)=p := by
  rcases p with ⟨h,u,c⟩
  have h1 : (h ++ (u ++ c)).extractLsb' 136 120=h := BitVec.extractLsb'_append_eq_left
  have h2 : (h ++ (u ++ c)).extractLsb' 0 136=u++c := BitVec.extractLsb'_append_eq_right
  have h3 : (u++c).extractLsb' 15 121=u := BitVec.extractLsb'_append_eq_left
  have h4 : (u++c).extractLsb' 0 15=c := BitVec.extractLsb'_append_eq_right
  simp only [split,join,h1,h2,h3,h4]

@[simp] theorem join_split (a : Answer) : join (split a)=a := by
  unfold join split
  rw [BitVec.extractLsb'_append_extractLsb',BitVec.extractLsb'_append_extractLsb']

def good (n : Nat) (u : Mid) : Prop := 0<u.toNat ∧ u.toNat≤489*n
instance (n : Nat) (u : Mid) : Decidable (good n u) := by unfold good;infer_instance
def index (u : Mid) := (u.toNat-1)/489
def witness (u : Mid) : Fin 489 := ⟨(u.toNat-1)%489,Nat.mod_lt _ (by decide)⟩
def word (i : Nat) (j : Fin 489) : Mid := BitVec.ofNat 121 (1+489*i+j.val)
def read (n : Nat) (a : Answer) : Option (Nat × Carry) :=
  let (_,u,c) := split a
  if good n u then some (index u,c) else none
def select (n : Nat) (t : Carry) (a : Answer) : Option Nat :=
  (read n a).bind fun (i,c) => if c=t then some i else none

/-- Zero, including the whole all-zero answer, never succeeds. -/
theorem zero_rejected (n : Nat) : read n (0#256)=none := by
  simp [read,split,good]

theorem word_value {n i : Nat} (bound : 489*n<2^121) (hi : i<n) (j : Fin 489) :
    (word i j).toNat=1+489*i+j.val := by
  have hj:=j.isLt
  simp [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 1+489*i+j.val<2^121 by omega)]

theorem fields_word {n i : Nat} (bound : 489*n<2^121) (hi : i<n) (j : Fin 489) :
    good n (word i j) ∧ index (word i j)=i ∧ witness (word i j)=j := by
  have hj:=j.isLt
  have hv:=word_value bound hi j
  refine ⟨?_,?_,?_⟩
  · unfold good; rw [hv]; omega
  · unfold index; rw [hv]; omega
  · apply Fin.ext; change ((word i j).toNat-1)%489=j.val;rw [hv];omega

theorem word_fields {n : Nat} (u : Mid) (hg : good n u) :
    index u<n ∧ word (index u) (witness u)=u := by
  unfold good at hg
  have hb:=u.isLt
  constructor
  · unfold index;omega
  · apply BitVec.eq_of_toNat_eq
    simp only [word,BitVec.toNat_ofNat,index,witness]
    have he : 1+489*((u.toNat-1)/489)+(u.toNat-1)%489=u.toNat := by omega
    rw [he,Nat.mod_eq_of_lt hb]

def emit (i : Nat) (t : Carry) (h : High) (j : Fin 489) : Answer := join (h,word i j,t)

theorem select_emit {n i : Nat} (bound : 489*n<2^121) (hi : i<n)
    (t : Carry) (h : High) (j : Fin 489) : select n t (emit i t h j)=some i := by
  obtain ⟨g,e,_⟩:=fields_word bound hi j
  simp [select,read,emit,g,e]

theorem read_select {n i : Nat} {t : Carry} {a : Answer}
    (ok : select n t a=some i) : good n (split a).2.1 ∧ index (split a).2.1=i ∧ (split a).2.2=t := by
  obtain ⟨⟨h,u,c⟩,rfl⟩ : ∃ p : Parts, a=join p := ⟨split a,(join_split a).symm⟩
  simp only [select,read,split_join] at ok ⊢
  by_cases hg : good n u
  · by_cases hc : c=t
    · simp [hg,hc] at ok;exact ⟨hg,ok,hc⟩
    · simp [hg,hc] at ok
  · simp [hg] at ok

structure Iso (A B : Type) where
  to : A → B
  inv : B → A
  inv_to : ∀ x, inv (to x)=x
  to_inv : ∀ y, to (inv y)=y

/-- Exact fiber on the actual 256-bit answer, with target carry and ordinal fixed. -/
def pairFiber (n : Nat) (bound : 489*n<2^121) (i : Fin n) (t : Carry) :
    Iso (High × Fin 489) {a : Answer // select n t a=some i.val} where
  to p := ⟨emit i.val t p.1 p.2,select_emit bound i.isLt t p.1 p.2⟩
  inv a := ((split a.val).1,witness (split a.val).2.1)
  inv_to := by rintro ⟨h,j⟩;simp [emit,(fields_word bound i.isLt j).2.2]
  to_inv := by
    rintro ⟨a,ha⟩
    apply Subtype.ext
    rcases read_select ha with ⟨g,e,c⟩
    change join ((split a).1,word i.val (witness (split a).2.1),t)=a
    rw [← e,(word_fields _ g).2,← c]
    exact join_split a

theorem accepted_fields {n : Nat} {t : Carry} {a : Answer}
    (ok : (select n t a).isSome=true) :
    good n (split a).2.1 ∧ index (split a).2.1<n ∧ (split a).2.2=t := by
  obtain ⟨h,_,hc⟩:=read_select (Option.eq_some_of_isSome ok)
  exact ⟨h,(word_fields _ h).1,hc⟩

/-- All answers accepted at a fixed carry: one ordinal, one high limb, one copy index. -/
def targetFiber (n : Nat) (bound : 489*n<2^121) (t : Carry) :
    Iso (Fin n × High × Fin 489) {a : Answer // (select n t a).isSome=true} where
  to p := ⟨emit p.1.val t p.2.1 p.2.2, by rw [select_emit bound p.1.isLt];rfl⟩
  inv a := (⟨index (split a.val).2.1,(accepted_fields a.property).2.1⟩,
    (split a.val).1,witness (split a.val).2.1)
  inv_to := by
    rintro ⟨i,h,j⟩
    apply Prod.ext
    · apply Fin.ext
      change index (split (emit i.val t h j)).2.1=i.val
      simp [emit,(fields_word bound i.isLt j).2.1]
    · simp [emit,(fields_word bound i.isLt j).2.2]
  to_inv := by
    rintro ⟨a,ha⟩
    apply Subtype.ext
    obtain ⟨g,_,hc⟩:=accepted_fields ha
    change join ((split a).1,word (index (split a).2.1) (witness (split a).2.1),t)=a
    rw [(word_fields _ g).2,←hc]
    exact join_split a

def shift (n : Nat) (d : Carry) (a : Answer) : Answer :=
  let (h,u,c) := split a
  if good n u then join (h,u,c ^^^ d) else a

theorem shift_reject {n : Nat} {a : Answer} (d : Carry) (h : read n a=none) :
    shift n d a=a := by
  obtain ⟨⟨hi,u,c⟩,rfl⟩ : ∃ p : Parts, a=join p := ⟨split a,(join_split a).symm⟩
  by_cases g : good n u <;> simp [read,shift,g] at *

theorem shift_involution (n : Nat) (d : Carry) (a : Answer) : shift n d (shift n d a)=a := by
  obtain ⟨⟨hi,u,c⟩,rfl⟩ : ∃ p : Parts, a=join p := ⟨split a,(join_split a).symm⟩
  by_cases g : good n u <;> simp [shift,g,BitVec.xor_assoc]

theorem shifted_target (n : Nat) (t d : Carry) (a : Answer) :
    select n (t ^^^ d) (shift n d a)=select n t a := by
  obtain ⟨⟨hi,u,c⟩,rfl⟩ : ∃ p : Parts, a=join p := ⟨split a,(join_split a).symm⟩
  have eqx : (c ^^^ d=t ^^^ d) ↔ c=t := by
    constructor
    · intro e;have h:=congrArg (fun x : Carry => x ^^^ d) e;simpa [BitVec.xor_assoc] using h
    · rintro rfl;rfl
  by_cases g : good n u <;> simp [shift,read,select,g,eqx]

def patch {I : Type} (n : I → Nat) (mask : I → Carry) (table : I → Answer) :=
  fun i => shift (n i) (mask i) (table i)

theorem patch_involution {I : Type} (n : I → Nat) (mask : I → Carry) (table : I → Answer) :
    patch n mask (patch n mask table)=table := by funext i;exact shift_involution _ _ _

def first {I : Type} (test : I → Option Nat) : List I → Option (I × Nat)
  | [] => none
  | i::is => match test i with | none => first test is | some j => some (i,j)

/-- For fixed targets at each address, changing targets and patching the same table
    preserves the first successful address and ordinal, also for repeated addresses. -/
theorem first_hit_patch {I : Type} (n : I → Nat) (t mask : I → Carry)
    (tab : I → Answer) (order : List I) :
    first (fun i => select (n i) (t i ^^^ mask i) (patch n mask tab i)) order =
    first (fun i => select (n i) (t i) (tab i)) order := by
  have e : (fun i => select (n i) (t i ^^^ mask i) (patch n mask tab i)) =
      fun i => select (n i) (t i) (tab i) := by funext i;exact shifted_target _ _ _ _
  rw [e]

theorem profile_bounds :
    489*3322680921384263066808867597085975<2^121 ∧
    489*3361878186677697584292042842708536<2^121 := by decide +kernel

end ShrincsGolfCandidate.Enum15
