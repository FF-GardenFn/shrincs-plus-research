import ShrincsGolfCandidate.SparseJoint.Buckets
namespace ShrincsGolfCandidate.SparseJoint

def wu (u : Nat) := min (u+1) 47
def nlU (t : Nat) := min (t+1) 52
def wt (t : Nat) := prior wu (nlU t)
def nlT (s : Nat) := min (s+1) 57
def count (s : Nat) := prior wt (nlT s)
def cap (s : Nat) := min (2^25) (258605*(137-s))
def ws (s : Nat) := count s * cap s
structure Shape where
  s : Nat
  t : Nat
  u : Nat
  v : Nat
  f : Nat
  deriving DecidableEq

def Shape.Valid (a : Shape) : Prop :=
  a.s<61 ∧ a.t<nlT a.s ∧ a.u<nlU a.t ∧ a.v<wu a.u ∧ a.f<cap a.s
instance (a : Shape) : Decidable a.Valid := by unfold Shape.Valid;infer_instance
def inner (a : Shape) := prior wu a.u + a.v
def ordinal (a : Shape) := prior wt a.t + inner a
def shapeRank (a : Shape) := prior ws a.s + push (cap a.s) a.f (ordinal a)

def shapeRead (x : Nat) : Option Shape := do
  let (s,k) ← pick ws 61 x
  let (t,j) ← pick wt (nlT s) (k/cap s)
  let (u,v) ← pick wu (nlU t) j
  pure ⟨s,t,u,v,k%cap s⟩

theorem bucket_lt {w : Nat → Nat} {n i r : Nat} (hi : i<n) (hr : r<w i) :
    prior w i+r<prior w n := by
  have up := prior_mono w (i:=i+1) (n:=n) (by omega)
  change prior w i+w i≤prior w n at up;omega
theorem push_lt {r m x n : Nat} (hm : m<r) (hx : x<n) : push r m x < n*r := by
  have up:=Nat.mul_le_mul_right r (show x+1≤n by omega)
  rw [Nat.add_mul,Nat.one_mul] at up
  unfold push;omega

theorem shape_bounds {a : Shape} (h : a.Valid) :
    inner a<wt a.t ∧ ordinal a<count a.s ∧ push (cap a.s) a.f (ordinal a)<ws a.s ∧
    shapeRank a<prior ws 61 := by
  obtain ⟨hs,ht,hu,hv,hf⟩:=h
  have i : inner a<wt a.t:=bucket_lt hu hv
  have j : ordinal a<count a.s:=bucket_lt ht i
  have k : push (cap a.s) a.f (ordinal a)<ws a.s:=push_lt hf j
  exact ⟨i,j,k,bucket_lt hs k⟩

theorem shape_reads_rank {a : Shape} (h : a.Valid) : shapeRead (shapeRank a)=some a := by
  obtain ⟨b1,b2,b3,_⟩:=shape_bounds h
  obtain ⟨hs,ht,hu,hv,hf⟩:=h
  have a0 := pick_enc ws hs b3
  have a1 := pick_enc wt ht b1
  have a2 := pick_enc wu hu hv
  have pp := pop_push (x:=ordinal a) hf
  change pick ws 61 (shapeRank a)=_ at a0
  change pick wt (nlT a.s) (ordinal a)=_ at a1
  change pick wu (nlU a.t) (inner a)=_ at a2
  simp [shapeRead,a0,pp.1,pp.2,a1,a2]

theorem shape_read_sound {x : Nat} {a : Shape} (h : shapeRead x=some a) :
    a.Valid ∧ shapeRank a=x := by
  cases e0 : pick ws 61 x with
  | none => simp [shapeRead,e0] at h
  | some sk =>
    obtain ⟨s,k⟩:=sk
    cases e1 : pick wt (nlT s) (k/cap s) with
    | none => simp [shapeRead,e0,e1] at h
    | some tj =>
      obtain ⟨t,j⟩:=tj
      cases e2 : pick wu (nlU t) j with
      | none => simp [shapeRead,e0,e1,e2] at h
      | some uv =>
        obtain ⟨u,v⟩:=uv
        simp [shapeRead,e0,e1,e2] at h
        subst a
        obtain ⟨hs,hk,rx⟩:=pick_sound ws e0
        obtain ⟨ht,hj,ro⟩:=pick_sound wt e1
        obtain ⟨hu,hv,ri⟩:=pick_sound wu e2
        have cp : 0<cap s := by unfold cap; omega
        refine ⟨⟨hs,ht,hu,hv,Nat.mod_lt _ cp⟩,?_⟩
        change prior ws s+push (cap s) (k%cap s) (prior wt t+(prior wu u+v))=x
        rw [ri,ro,push_pop,rx]

end ShrincsGolfCandidate.SparseJoint
