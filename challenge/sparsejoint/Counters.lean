import ShrincsGolfCandidate.SparseJoint.Shape
namespace ShrincsGolfCandidate.SparseJoint

structure Four where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq
structure Groups where
  f : Nat
  x : Four
  deriving DecidableEq

def Four.Small (m : Four) : Prop := m.a<94753 ∧ m.b<94753 ∧ m.c<112646 ∧ m.d<87945
def mix (m : Four) (z : Nat) :=
  push 94753 m.a (push 94753 m.b (push 112646 m.c (push 87945 m.d z)))
def unmix (n : Nat) : Nat × Four :=
  let b:=n/94753
  let c:=b/94753
  let d:=c/112646
  (d/87945,⟨n%94753,b%94753,c%112646,d%87945⟩)

theorem unmix_small (n : Nat) : (unmix n).2.Small :=
  ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩
theorem mix_back (n : Nat) : mix (unmix n).2 (unmix n).1=n := by
  simp only [mix,unmix,push_pop]
theorem unmix_back {m : Four} (h : m.Small) (z : Nat) : unmix (mix m z)=(z,m) := by
  obtain ⟨a,b,c,d⟩:=h
  simp only [mix,unmix,(pop_push a).1,(pop_push a).2,(pop_push b).1,(pop_push b).2,
    (pop_push c).1,(pop_push c).2,(pop_push d).1,(pop_push d).2]
theorem mix_lt {m : Four} (h : m.Small) {z bound : Nat} (hz : z<bound) :
    mix m z < bound*87945*112646*94753*94753 :=
  push_lt h.1 (push_lt h.2.1 (push_lt h.2.2.1 (push_lt h.2.2.2 hz)))

def hi (x : Four) : Four := ⟨x.a/94753,x.b/94753,x.c/112646,x.d/87945⟩
def lo (x : Four) : Four := ⟨x.a%94753,x.b%94753,x.c%112646,x.d%87945⟩
def join4 (h m : Four) : Four := ⟨push 94753 m.a h.a,push 94753 m.b h.b,
  push 112646 m.c h.c,push 87945 m.d h.d⟩
def shape (g : Groups) : Shape :=
  let h:=hi g.x
  ⟨h.a+(h.b+(h.c+h.d)),h.b+(h.c+h.d),h.c+h.d,h.d,g.f⟩
def diffs (p : Shape) : Four := ⟨p.s-p.t,p.t-p.u,p.u-p.v,p.v⟩
def restoreGroups (p : Shape) (m : Four) : Groups := ⟨p.f,join4 (diffs p) m⟩
theorem lo_small (x : Four) : (lo x).Small :=
  ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩
theorem join_split (x : Four) : join4 (hi x) (lo x)=x := by simp only [join4,hi,lo,push_pop]
theorem split_join (h : Four) {m : Four} (ok : m.Small) : hi (join4 h m)=h ∧ lo (join4 h m)=m := by
  obtain ⟨a,b,c,d⟩:=ok
  simp only [join4,hi,lo,(pop_push a).1,(pop_push a).2,(pop_push b).1,(pop_push b).2,
    (pop_push c).1,(pop_push c).2,(pop_push d).1,(pop_push d).2,and_self]
theorem restore_split (g : Groups) : restoreGroups (shape g) (lo g.x)=g := by
  have e : diffs (shape g)=hi g.x := by simp [diffs,shape]
  change (⟨g.f,join4 (diffs (shape g)) (lo g.x)⟩ : Groups)=g
  rw [e,join_split]
theorem split_restored {p : Shape} {m : Four} (hv : p.Valid) (hm : m.Small) :
    shape (restoreGroups p m)=p ∧ lo (restoreGroups p m).x=m := by
  obtain ⟨_,ht,hu,hv',_⟩:=hv
  unfold nlT at ht;unfold nlU at hu;unfold wu at hv'
  obtain ⟨a,b⟩:=split_join (diffs p) hm
  refine ⟨?_,b⟩
  simp only [shape,restoreGroups]
  rw [a]
  dsimp only [diffs]
  have e1 : p.u-p.v+p.v=p.u := by omega
  have e2 : p.t-p.u+p.u=p.t := by omega
  have e3 : p.s-p.t+p.t=p.s := by omega
  rw [e1,e2,e3]

def encodeCounters (g : Groups) : Option Nat :=
  if (shape g).Valid then some (mix (lo g.x) (shapeRank (shape g))) else none
def decodeCounters (n : Nat) : Option Groups :=
  (shapeRead (unmix n).1).map (fun p => restoreGroups p (unmix n).2)

theorem decode_encode {g : Groups} {n : Nat} (h : encodeCounters g=some n) : decodeCounters n=some g := by
  unfold encodeCounters at h
  split at h
  next hv =>
    cases h
    simp only [decodeCounters,unmix_back (lo_small _),shape_reads_rank hv,Option.map_some,restore_split]
  next => contradiction
theorem encode_decode {n : Nat} {g : Groups} (h : decodeCounters n=some g) : encodeCounters g=some n := by
  cases e : shapeRead (unmix n).1 with
  | none => simp [decodeCounters,e] at h
  | some p =>
    simp [decodeCounters,e] at h
    subst g
    obtain ⟨hv,hr⟩:=shape_read_sound e
    obtain ⟨hs,hl⟩:=split_restored hv (unmix_small n)
    simp only [encodeCounters,hs,hl,if_pos hv,hr,mix_back]

def Raw (g : Groups) : Prop := g.f<2^25 ∧ g.x.a<2^23 ∧ g.x.b<2^23 ∧ g.x.c<2^23 ∧ g.x.d<2^22
theorem restored_raw {p : Shape} {m : Four} (hp : p.Valid) (hm : m.Small) : Raw (restoreGroups p m) := by
  obtain ⟨hs,ht,hu,hv,hf⟩:=hp
  obtain ⟨a,b,c,d⟩:=hm
  unfold nlT at ht;unfold nlU at hu;unfold wu at hv;unfold cap at hf
  unfold Raw restoreGroups join4 diffs push
  dsimp only
  omega
theorem decoded_raw {n : Nat} {g : Groups} (h : decodeCounters n=some g) : Raw g := by
  cases e : shapeRead (unmix n).1 with
  | none => simp [decodeCounters,e] at h
  | some p =>
    simp [decodeCounters,e] at h
    subst g; exact restored_raw (shape_read_sound e).1 (unmix_small _)

end ShrincsGolfCandidate.SparseJoint
