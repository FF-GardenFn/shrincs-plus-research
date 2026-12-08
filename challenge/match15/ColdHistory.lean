import ShrincsGolfCandidate.Enum15.Full.Match15.Cold
namespace ShrincsGolfCandidate.Enum15.Full.Match15
set_option maxRecDepth 8192

/-- Every completed earlier search trial contributes its pad input and its own
distinctly tagged merge sites. This is a statement about the actual Reader. -/
private theorem pad_from_left (f : FixedHalves) (g : Q → A256) (side : Bool) (j k : Nat)
    (hj : j<2^64) (hk : k<2^64) (h : padQ f.seed side j∈(leftTrial f k).queries g) :
    side=false ∧ j=k := by
  simp only [leftTrial,rawAsk,rawDone,Reader.queries,List.mem_cons,List.not_mem_nil,or_false,id_eq] at h
  rcases h with h|h|h|h
  · exact (pad_coords hj hk h).2
  · exact False.elim (pad_not_row _ _ _ .l5 _ _ h)
  · exact False.elim (pad_not_row _ _ _ .l6 _ _ h)
  · exact False.elim (pad_not_row _ _ _ .l7 _ _ h)

private theorem pad_from_right (f : FixedHalves) (g : Q → A256) (side : Bool) (j k : Nat)
    (hj : j<2^64) (hk : k<2^64) (h : padQ f.seed side j∈(rightTrial f k).queries g) :
    side=true ∧ j=k := by
  simp only [rightTrial,rawAsk,rawDone,Reader.queries,List.mem_cons,List.not_mem_nil,or_false,id_eq] at h
  rcases h with h|h|h
  · exact (pad_coords hj hk h).2
  · exact False.elim (pad_not_row _ _ _ .r6 _ _ h)
  · exact False.elim (pad_not_row _ _ _ .r7 _ _ h)

def oldQueries (base : List Q) (f : FixedHalves) (g : Q → A256) (l r : Nat) :=
  base ++ (List.range l).flatMap (fun k=>(leftTrial f k).queries g) ++
    (List.range r).flatMap (fun k=>(rightTrial f k).queries g)

theorem next_pad_absent (base : List Q) (f : FixedHalves) (g : Q → A256) (side : Bool)
    (l r : Nat) (lc : l≤1024) (rc : r≤32768)
    (baseClear : padQ f.seed side (if side then r else l)∉base) :
    padQ f.seed side (if side then r else l)∉oldQueries base f g l r := by
  intro h;simp only [oldQueries,List.mem_append,List.mem_flatMap] at h
  rcases h with (h|⟨k,hk,found⟩)|⟨k,hk,found⟩
  · exact baseClear h
  · have lt:=List.mem_range.mp hk
    have bound : (if side then r else l)<2^64 := by cases side <;> simp <;> omega
    obtain ⟨hs,he⟩:=pad_from_left _ _ _ _ _ bound (by omega) found
    subst side;simp at he;omega
  · have lt:=List.mem_range.mp hk
    have bound : (if side then r else l)<2^64 := by cases side <;> simp <;> omega
    obtain ⟨hs,he⟩:=pad_from_right _ _ _ _ _ bound (by omega) found
    subst side;simp at he;omega

private theorem flat_length (xs : List X) (f : X → List Y) (n : Nat) (h : ∀x,(f x).length=n) :
    (xs.flatMap f).length=xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,ih,h,
      Nat.add_mul,Nat.one_mul];omega

theorem old_count (base : List Q) (f : FixedHalves) (g : Q → A256) (l r : Nat) :
    (oldQueries base f g l r).length=base.length+l*4+r*3 := by
  simp only [oldQueries,List.length_append,flat_length _ _ 4 (fun k=>(trial_bills f k g).1),
    flat_length _ _ 3 (fun k=>(trial_bills f k g).2),List.length_range]

theorem old_budget (base : List Q) (f : FixedHalves) (g : Q → A256) (l r : Nat)
    (hb : base.length≤416*941+411) (hl : l≤1024) (hr : r≤32768) :
    (oldQueries base f g l r).length≤2^22 := by rw [old_count];omega

/-- Initial keygen has three families of short calls (PRF, chain, Merkle)
with low header byte 0 or 1, plus longer WOTS compression frames. -/
inductive BuilderKey : Q → Prop where
  | short (a b c d e f g h : BitVec 64) (tag : a.toNat%256≠5) :
      BuilderKey (words8 a b c d e f g h)
  | long (q : Q) (size : q.1 ≠ 0) : BuilderKey q

theorem builder_clear (base : List Q) (kind : ∀q∈base,BuilderKey q)
    (seed : N128) (side : Bool) (j : Nat) : padQ seed side j∉base := by
  intro h
  have disjoint (q : Q) (s : BuilderKey q) : padQ seed side j≠q := by
    cases s with
    | short a b c d e f g h tag =>
      intro eq;have head:=(block_injective _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq).1
      exact tag (by rw [←head];decide)
    | long q size => intro eq;exact size (congrArg Sigma.fst eq.symm)
  exact disjoint _ (kind _ h) rfl

end ShrincsGolfCandidate.Enum15.Full.Match15
