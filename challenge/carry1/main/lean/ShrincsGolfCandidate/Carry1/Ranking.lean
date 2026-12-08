import ShrincsGolfCandidate.Carry1.HWots
import ShrincsGolfCandidate.Carry1.DecodeC

/-!
# Carry1 · the executable ranking as an instance of the generic decoders

New file of the carry entry built on the accepted 2,881-byte leader (Apache License 2.0 repository).

`wotsRanking := unrankWotsEquiv` is a `WotsRanking`; at this ranking the generic decoders of `Carry1/HWots.lean`
are the concrete decoders of `Carry1/DecodeC.lean` that the scheme runs:
* `carryT_eq_htDigitRadix : carryT l = htDigitRadix l`;
* `wordOf_wotsRanking : wordOf wotsRanking l r = unrankWots l (r % N_HTX l)`;
* `decodePair_wotsRanking : decodePair wotsRanking l ans = decodePairC l ans`;
* `decodeTarget_wotsRanking : decodeTarget wotsRanking l c ans = decodeTargetC l c ans`;
* `decodePairC_spec`: `decodePairC l ans` computes `unrankWots l (x mod N)` and the digit `(x / N) mod T`.

This file imports `Carry1/HWots.lean`, hence the leader's security modules `SiteMass2899` and
`BlindGame2899.Patch`: it builds only where those build.
-/

namespace ShrincsGolfCandidate.Carry1

open ShrincsGolf ShrincsGolfCandidate.Bgs4 ShrincsGolfCandidate.Bgs4.Codebook

/-- The executable rank bijection of `Carry1/WotsRank.lean` at every layer. -/
noncomputable def wotsRanking : WotsRanking := unrankWotsEquiv

theorem carryT_eq_htDigitRadix (l : Nat) : carryT l = htDigitRadix l := (htDigitRadix_eq l).symm

theorem hWotsX136_eq_hwX (ans : BitVec 256) : hWotsX136 ans = hwX ans := rfl

theorem wotsRanking_apply (l : Nat) (r : Fin (N_HTX l)) : (wotsRanking l r).val = unrankWots l r.val := rfl

theorem wordOf_wotsRanking (l r : Nat) : wordOf wotsRanking l r = unrankWots l (r % N_HTX l) := rfl

theorem rankOf_wotsRanking {l : Nat} {v : WotsDigits} (hv : wotsValidX l v) :
    rankOf wotsRanking l v = rankWots l v := by
  have h1 : wordOf wotsRanking l (rankWots l v) = v := by
    rw [wordOf_wotsRanking, Nat.mod_eq_of_lt (rankWots_lt hv)]; exact unrankWots_rankWots hv
  have h2 := rankOf_wordOf wotsRanking l (rankWots l v)
  rw [h1, Nat.mod_eq_of_lt (rankWots_lt hv)] at h2
  exact h2

theorem hwCap_eq (l : Nat) : WOTS_HIT_K * carryT l * N_HTX l = hwCap l := by
  rw [carryT_eq_htDigitRadix]
  rfl

/-- The generic pair decoder at the executable ranking is the scheme's concrete decoder. -/
theorem decodePair_wotsRanking (l : Nat) (ans : BitVec 256) :
    decodePair wotsRanking l ans = decodePairC l ans := by
  rw [decodePair_eq]
  unfold decodePairC
  rw [hWotsX136_eq_hwX, hwCap_eq, carryT_eq_htDigitRadix]
  rfl

theorem decodeTarget_wotsRanking (l c : Nat) (ans : BitVec 256) :
    decodeTarget wotsRanking l c ans = decodeTargetC l c ans := by
  unfold decodeTarget decodeTargetC
  rw [decodePair_wotsRanking]
  cases decodePairC l ans with
  | none => rfl
  | some p => rcases p with ⟨v, d⟩; rfl

theorem decodeRef_wotsRanking (l : Nat) (ans : BitVec 256) :
    decodeRef wotsRanking l ans = decodeTargetC l 0 ans := decodeTarget_wotsRanking l 0 ans

/-- What the concrete pair decoder computes: the word of rank `x mod N_l` and the digit `(x / N_l) mod T_l`, on
    `x = ans[0 .. 136) < 474 · T_l · N_l`. -/
theorem decodePairC_spec (l : Nat) (ans : BitVec 256) :
    decodePairC l ans =
      if hwX ans < WOTS_HIT_K * htDigitRadix l * N_HTX l then
        some (unrankWots l (hwX ans % N_HTX l), (hwX ans / N_HTX l) % htDigitRadix l)
      else none := rfl

end ShrincsGolfCandidate.Carry1

#print axioms ShrincsGolfCandidate.Carry1.decodePair_wotsRanking
#print axioms ShrincsGolfCandidate.Carry1.decodeTarget_wotsRanking
#print axioms ShrincsGolfCandidate.Carry1.rankOf_wotsRanking
