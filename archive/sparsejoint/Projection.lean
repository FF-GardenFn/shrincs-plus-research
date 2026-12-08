import ShrincsGolf.Security
namespace ShrincsGolfCandidate.SparseJoint
open ShrincsGolf OracleSpec
namespace Projection

variable {L S : Sizes}
abbrev Sig (sz : Sizes) := Bytes sz.signature
def logMap (pack : Sig L → Option (Sig S)) (l : SigningLog L) : SigningLog S :=
  l.map fun e => ⟨e.1,e.2.bind pack⟩
theorem lifetime (p : Sig L → Option (Sig S)) (l : SigningLog L) :
    (logMap p l).WithinLifetime ↔ l.WithinLifetime := by simp [logMap,SigningLog.WithinLifetime]
theorem contains (p : Sig L → Option (Sig S)) (l : SigningLog L)
    (m : Message) (x : Sig L) (y : Sig S) (he : p x=some y) (h : l.Contains m x) :
    (logMap p l).Contains m y := by
  obtain ⟨e,he',hm,hv⟩:=h
  exact ⟨⟨e.1,e.2.bind p⟩,List.mem_map_of_mem he',hm,by rw [hv];exact he⟩
theorem fresh (p : Sig L → Option (Sig S)) (l : SigningLog L)
    (m : Message) (x : Sig L) (y : Sig S) (he : p x=some y) (h : ¬(logMap p l).Contains m y) :
    ¬l.Contains m x := fun seen => h (@contains L S p l m x y he seen)
def pureLift {A X Y : Type} (decode : X → Option Y) (reject : A) (parent : Y → A) (z : X) : A :=
  (decode z).elim reject parent
theorem lift_ok {A X Y : Type} (decode : X → Option Y) (reject : A) (parent : Y → A) (z : X) (w : Y)
    (ok : decode z=some w) : pureLift decode reject parent z=parent w := by rw [pureLift,ok];rfl
theorem lift_no {A X Y : Type} (decode : X → Option Y) (reject : A) (parent : Y → A) (z : X)
    (no : decode z=none) : pureLift decode reject parent z=reject := by rw [pureLift,no];rfl

end Projection
end ShrincsGolfCandidate.SparseJoint
