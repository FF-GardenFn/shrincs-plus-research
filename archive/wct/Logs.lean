import ShrincsGolf.Security
import ShrincsGolfCandidate.WctCompact.Wire

namespace ShrincsGolfCandidate.WctCompact
open ShrincsGolf OracleSpec

abbrev compactSizes : Sizes := ⟨3598⟩
abbrev fullSizes : Sizes := ⟨3599⟩
abbrev Entry (s : Sizes) := (m : (SigningSpec s).Domain) × (SigningSpec s).Range m

def packEntry (v : Entry fullSizes) : Entry compactSizes := ⟨v.1,v.2.map pack⟩
def packLog (l : SigningLog fullSizes) : SigningLog compactSizes := l.map packEntry

theorem packLog_nil : packLog []=[] := rfl
theorem packLog_request (m : Message) (x : Option (Bytes 3599)) :
    packLog [⟨m,x⟩] = [⟨m,x.map pack⟩] := rfl
theorem packLog_append (l l' : SigningLog fullSizes) :
    packLog (l++l') = packLog l ++ packLog l' := List.map_append
theorem packLog_length (l : SigningLog fullSizes) : (packLog l).length=l.length :=
  List.length_map packEntry
theorem log_lifetime (l : SigningLog fullSizes) :
    (packLog l).WithinLifetime ↔ l.WithinLifetime := by
  unfold SigningLog.WithinLifetime; rw [packLog_length]

/-- The winning direction works even if an arbitrary historical answer were outside Domain. -/
theorem log_contains_forward (l : SigningLog fullSizes) (m : Message) (x : Bytes 3598)
    (h : l.Contains m (expand x)) : (packLog l).Contains m x := by
  obtain ⟨entry,he,hm,hs⟩ := h
  exact ⟨packEntry entry, List.mem_map.mpr ⟨entry,he,rfl⟩,hm,by
    change Option.map pack entry.2=some x
    rw [hs]; simp only [Option.map_some,pack_expand]⟩

theorem log_fresh (l : SigningLog fullSizes) (m : Message) (x : Bytes 3598) :
    ¬(packLog l).Contains m x → ¬l.Contains m (expand x) :=
  fun fresh seen => fresh (log_contains_forward l m x seen)

def DomainLog (l : SigningLog fullSizes) : Prop :=
  ∀ entry ∈ l, ∀ y, entry.2=some y → Domain y

theorem log_contains_back (l : SigningLog fullSizes) (m : Message) (x : Bytes 3598)
    (hd : DomainLog l) (h : (packLog l).Contains m x) : l.Contains m (expand x) := by
  obtain ⟨entry,he,hm,hs⟩ := h
  obtain ⟨e,he0,rfl⟩ := List.mem_map.mp he
  change Option.map pack e.2=some x at hs
  cases hr : e.2 with
  | none => rw [hr] at hs; cases hs
  | some y =>
    have eq : pack y=x := Option.some.inj (by simpa only [hr,Option.map_some] using hs)
    exact ⟨e,he0,hm,by rw [←eq,expand_pack _ (hd e he0 y hr),hr]⟩

theorem log_contains_iff (l : SigningLog fullSizes) (m : Message) (x : Bytes 3598)
    (hd : DomainLog l) : (packLog l).Contains m x ↔ l.Contains m (expand x) :=
  ⟨log_contains_back l m x hd, log_contains_forward l m x⟩

end ShrincsGolfCandidate.WctCompact
