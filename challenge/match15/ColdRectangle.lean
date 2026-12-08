import ShrincsGolfCandidate.Enum15.Full.Match15.ColdHistory
namespace ShrincsGolfCandidate.Enum15.Full.Match15

def cross (xs : List X) (ys : List Y) := xs.flatMap (fun x=>ys.map (fun y=>(x,y)))
private theorem cross_size (xs : List X) (ys : List Y) :
    (cross xs ys).length=xs.length*ys.length := by
  induction xs with
  | nil => simp [cross]
  | cons x xs ih =>
    change ((ys.map _ ) ++ cross xs ys).length=(_+1)*_
    rw [List.length_append,List.length_map,ih,Nat.add_mul,Nat.one_mul,Nat.add_comm]

private theorem cross_unique {xs : List X} {ys : List Y} (hx : xs.Nodup) (hy : ys.Nodup) :
    (cross xs ys).Nodup := by
  rw [cross,List.Nodup,List.pairwise_flatMap]
  constructor
  · intro x _;rw [List.pairwise_map]
    exact hy.imp (fun ne e=>ne (congrArg Prod.snd e))
  · apply hx.imp
    intro x x' ne p hp p' hp' eq
    obtain ⟨_,_,rfl⟩:=List.mem_map.mp hp
    obtain ⟨_,_,rfl⟩:=List.mem_map.mp hp'
    exact ne (congrArg Prod.fst eq)

private theorem in_cross (z : X × Y) (xs : List X) (ys : List Y) :
    z∈cross xs ys ↔ z.1∈xs ∧ z.2∈ys := by
  rcases z with ⟨x,y⟩
  simp [cross]

noncomputable def leftRect (old : List Q) (f : FixedHalves) (labels : List Lab15) :=
  cross (freshRows old .l5 f.l5) (cross (freshRows old .l6 f.l6)
    (cross (freshRows old .l7 f.l7) (cross labels (alphabet 241))))
noncomputable def rightRect (old : List Q) (f : FixedHalves) (labels : List Lab15) :=
  cross (freshRows old .r6 f.r6) (cross (freshRows old .r7 f.r7) (cross labels (alphabet 241)))

private theorem fresh_unique (old : List Q) (s : MergeSite) (f : N128) :
    (freshRows old s f).Nodup := (alphabet_nodup 256).sublist (List.filter_sublist ..)

theorem rectangles_unique (old : List Q) (f : FixedHalves) (labels : List Lab15) (distinct : labels.Nodup) :
    (leftRect old f labels).Nodup ∧ (rightRect old f labels).Nodup :=
  ⟨cross_unique (fresh_unique ..) (cross_unique (fresh_unique ..) (cross_unique (fresh_unique ..)
      (cross_unique distinct (alphabet_nodup 241)))),
   cross_unique (fresh_unique ..) (cross_unique (fresh_unique ..) (cross_unique distinct (alphabet_nodup 241)))⟩

theorem rectangles_size (old : List Q) (f : FixedHalves) (labels : List Lab15) :
    (leftRect old f labels).length=leftMass old f labels.length ∧
    (rightRect old f labels).length=rightMass old f labels.length := by
  simp only [leftRect,rightRect,cross_size,alphabet_size,leftMass,rightMass,Nat.mul_assoc,and_self]

/-- Connect cardinality, distinct fresh actual queries, and correct result.  Each
tuple describes one disjoint cylinder in any whole table compatible with the past. -/
theorem left_rectangle_witness (old : List Q) (f : FixedHalves) (j : Nat) (labels : List Lab15)
    (a b c : A256) (y : Lab15) (z : BitVec 241) (pad : padQ f.seed false j∉old)
    (mem : (a,b,c,y,z)∈leftRect old f labels) :
    y∈labels ∧ (lqs f j a b c).Nodup ∧ (∀q∈lqs f j a b c,q∉old) ∧
    ∀g : Q → A256, (leftTrial f j).views g=[a,b,c,terminalRaw y z] →
      labN ((leftTrial f j).result g)=y := by
  simp only [leftRect,in_cross] at mem
  exact ⟨mem.2.2.2.1,left_distinct ..,left_new old f j a b c pad mem.1 mem.2.1 mem.2.2.1,
    fun g=>left_wins g f j a b c y z⟩

theorem right_rectangle_witness (old : List Q) (f : FixedHalves) (j : Nat) (labels : List Lab15)
    (a b : A256) (y : Lab15) (z : BitVec 241) (pad : padQ f.seed true j∉old)
    (mem : (a,b,y,z)∈rightRect old f labels) :
    y∈labels ∧ (rqs f j a b).Nodup ∧ (∀q∈rqs f j a b,q∉old) ∧
    ∀g : Q → A256, (rightTrial f j).views g=[a,b,terminalRaw y z] →
      labN ((rightTrial f j).result g)=y := by
  simp only [rightRect,in_cross] at mem
  exact ⟨mem.2.2.1,right_distinct ..,right_new old f j a b pad mem.1 mem.2.1,
    fun g=>right_wins g f j a b y z⟩

end ShrincsGolfCandidate.Enum15.Full.Match15
