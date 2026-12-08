import AlphabetCount
import Fiber
namespace ShrincsGolfCandidate.Enum15.Full.Root20
open ShrincsGolfCandidate.Enum15
open ShrincsGolfCandidate.Enum15.Language
set_option maxRecDepth 8192

abbrev NE := 3163201056764455851279095795159280
abbrev NL := 3248604555607524564820468934921955
abbrev NT := 3191963106253740345227956446333142

theorem new_early : count 65 20 521 1=NE := by
  rw [count_eq_digit (2^192) 65 20 521 1 (by decide) (by decide) (by decide) (by decide)]
  decide +kernel
theorem new_late : count 43 22 400 1=NL := by
  rw [count_eq_digit (2^192) 43 22 400 1 (by decide) (by decide) (by decide) (by decide)]
  decide +kernel
theorem new_top : count 43 22 399 1=NT := by
  rw [count_eq_digit (2^192) 43 22 399 1 (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem capacities : 56317*(489*NE+1)≤2^136 ∧ 54837*(489*NL+1)≤2^136 ∧
    55810*(489*NT+1)≤2^136 := by decide +kernel

abbrev Low20 := BitVec 136
def lower (a : Answer) : Low20 := a.extractLsb' 0 136
def upper (a : Answer) : High := a.extractLsb' 136 120
def selected (C N t : Nat) (a : Answer) : Option Nat :=
  if 0<(lower a).toNat/C ∧ (lower a).toNat/C≤489*N ∧ (lower a).toNat%C=t
  then some (((lower a).toNat/C-1)/489) else none
def unit (r j : Nat) := 1+489*r+j
def lowWord (C t r j : Nat) := t+C*unit r j
def emit20 (C t r : Nat) (h : High) (j : Fin 489) : Answer := h ++ BitVec.ofNat 136 (lowWord C t r j.val)
def tag (C : Nat) (a : Answer) : Fin 489 := ⟨(((lower a).toNat/C)-1)%489,Nat.mod_lt _ (by decide)⟩

theorem low_bound {C N t r j : Nat} (room : C*(489*N+1)≤2^136) (hr : r<N) (ht : t<C) (hj : j<489) :
    lowWord C t r j<2^136 := by
  have u : unit r j+1≤489*N+1 := by unfold unit;omega
  calc
    lowWord C t r j < C*(unit r j+1) := by unfold lowWord;rw [Nat.mul_succ];omega
    _ ≤ _ := Nat.mul_le_mul_left C u
    _ ≤ _ := room

theorem low_read {C N t r : Nat} (room : C*(489*N+1)≤2^136) (hr : r<N) (ht : t<C)
    (h : High) (j : Fin 489) :
    (lower (emit20 C t r h j)).toNat/C=unit r j.val ∧
    (lower (emit20 C t r h j)).toNat%C=t ∧ upper (emit20 C t r h j)=h := by
  have pos : 0<C := by omega
  have lo : lower (emit20 C t r h j)=BitVec.ofNat 136 (lowWord C t r j.val) :=
    BitVec.extractLsb'_append_eq_right
  have hi : upper (emit20 C t r h j)=h := BitVec.extractLsb'_append_eq_left
  rw [lo,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (low_bound room hr ht j.isLt)]
  refine ⟨?_,?_,hi⟩
  · simp [lowWord,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt ht]
  · simp [lowWord,Nat.mod_eq_of_lt ht]

theorem emit_reads {C N t r : Nat} (room : C*(489*N+1)≤2^136) (hr : r<N) (ht : t<C)
    (h : High) (j : Fin 489) :
    selected C N t (emit20 C t r h j)=some r ∧ tag C (emit20 C t r h j)=j := by
  obtain ⟨a,b,_⟩:=low_read room hr ht h j
  have jj:=j.isLt
  constructor
  · unfold selected
    rw [a,b,if_pos (by unfold unit;omega)]
    congr 1;unfold unit;omega
  · apply Fin.ext
    change ((lower (emit20 C t r h j)).toNat/C-1)%489=j.val
    rw [a];unfold unit;omega

theorem select_info {C N t r : Nat} {a : Answer} (h : selected C N t a=some r) :
    0<(lower a).toNat/C ∧ (lower a).toNat/C≤489*N ∧ (lower a).toNat%C=t ∧
      ((lower a).toNat/C-1)/489=r := by
  unfold selected at h
  split at h
  · rename_i good;exact ⟨good.1,good.2.1,good.2.2,Option.some.inj h⟩
  · contradiction

theorem restore_selected {C N t r : Nat} {a : Answer} (h : selected C N t a=some r) :
    emit20 C t r (upper a) (tag C a)=a := by
  obtain ⟨pos,_,target,which⟩:=select_info h
  let y:=(lower a).toNat
  have u : unit r (tag C a).val=y/C := by
    have := Nat.mod_add_div (y/C-1) 489
    change (y/C-1)/489=r at which
    change 0<y/C at pos
    change 1+489*r+(y/C-1)%489=y/C
    omega
  have low : lowWord C t r (tag C a).val=y := by
    unfold lowWord;rw [u,←target];exact Nat.mod_add_div y C
  unfold emit20;rw [low]
  change upper a ++ BitVec.ofNat 136 (lower a).toNat=a
  rw [BitVec.ofNat_toNat];exact BitVec.extractLsb'_append_extractLsb'

def rankFiber20 (C N : Nat) (room : C*(489*N+1)≤2^136) (t : Fin C) (r : Fin N) :
    Iso (High × Fin 489) {a : Answer // selected C N t.val a=some r.val} where
  to p := ⟨emit20 C t.val r.val p.1 p.2,(emit_reads room r.isLt t.isLt p.1 p.2).1⟩
  inv a := (upper a.val,tag C a.val)
  inv_to := by
    rintro ⟨h,j⟩
    exact Prod.ext (low_read room r.isLt t.isLt h j).2.2 (emit_reads room r.isLt t.isLt h j).2
  to_inv := by rintro ⟨a,ha⟩;apply Subtype.ext;exact restore_selected ha

def vector20 (C w n s : Nat) (t : Nat) (a : Answer) :=
  (selected C (count w n s 1) t a).bind (unrank w n s 1)

theorem vec_iff {C w n s t : Nat} {a : Answer} {ds : List Nat} (legal : Legal w n s 1 ds) :
    vector20 C w n s t a=some ds ↔ selected C (count w n s 1) t a=some (rank w n s 1 ds) := by
  unfold vector20
  cases r:selected C (count w n s 1) t a with
  | none => simp
  | some v =>
    obtain ⟨_,ub,_,ee⟩:=select_info r
    have vlt : v<count w n s 1 := by omega
    obtain ⟨xs,back,_,rx⟩:=unrank_in_range _ _ _ _ _ vlt
    simp only [Option.bind_some]
    constructor
    · intro h;rw [back] at h;cases Option.some.inj h;exact congrArg some rx.symm
    · intro h;rw [Option.some.inj h];exact (rank_in_range _ _ _ _ _ legal).2

def vectorFiber20 (C w n s : Nat) (room : C*(489*count w n s 1+1)≤2^136)
    (t : Fin C) (ds : List Nat) (ok : Legal w n s 1 ds) :
    Iso (High × Fin 489) {a : Answer // vector20 C w n s t.val a=some ds} :=
  let f:=rankFiber20 C _ room t ⟨rank w n s 1 ds,(rank_in_range _ _ _ _ _ ok).1⟩
  { to p:=⟨(f.to p).val,(vec_iff ok).2 (f.to p).property⟩
    inv a:=f.inv ⟨a.val,(vec_iff ok).1 a.property⟩
    inv_to:=fun p=>f.inv_to p
    to_inv:=by
      intro a;apply Subtype.ext
      exact congrArg (fun v : {v : Answer // selected C (count w n s 1) t.val v=some (rank w n s 1 ds)} => v.val)
        (f.to_inv ⟨a.val,(vec_iff ok).1 a.property⟩) }

theorem early_fiber (v : List Nat) (legal : Legal 65 20 521 1 v) (t : Fin 56317) :
    Nonempty (Iso (High × Fin 489) {a : Answer // vector20 56317 65 20 521 t.val a=some v}) :=
  ⟨vectorFiber20 _ _ _ _ (by rw [new_early];exact capacities.1) t v legal⟩
theorem late_fiber (v : List Nat) (legal : Legal 43 22 400 1 v) (t : Fin 54837) :
    Nonempty (Iso (High × Fin 489) {a : Answer // vector20 54837 43 22 400 t.val a=some v}) :=
  ⟨vectorFiber20 _ _ _ _ (by rw [new_late];exact capacities.2.1) t v legal⟩
theorem top_fiber (v : List Nat) (legal : Legal 43 22 399 1 v) (t : Fin 55810) :
    Nonempty (Iso (High × Fin 489) {a : Answer // vector20 55810 43 22 399 t.val a=some v}) :=
  ⟨vectorFiber20 _ _ _ _ (by rw [new_top];exact capacities.2.2) t v legal⟩

theorem decoded_legal {C w n s t : Nat} {a : Answer} {v : List Nat}
    (got : vector20 C w n s t a=some v) : Legal w n s 1 v := by
  unfold vector20 at got
  cases h : selected C (count w n s 1) t a with
  | none => simp [h] at got
  | some r =>
    obtain ⟨_,ub,_,eq⟩:=select_info h
    have hr : r<count w n s 1 := by omega
    obtain ⟨xs,go,isLegal,_⟩:=unrank_in_range _ _ _ _ _ hr
    simp [h,go] at got;subst v;exact isLegal

end ShrincsGolfCandidate.Enum15.Full.Root20
