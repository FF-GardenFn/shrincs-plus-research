import ShrincsGolfCandidate.WctCompact.Wire
import ShrincsGolfCandidate.Wct5.Scheme

namespace ShrincsGolfCandidate.WctCompact
open ShrincsGolf ShrincsGolfCandidate.Wct5 ShrincsGolfCandidate.Wct5.Codebook ShrincsGolfCandidate.Wct5.Scheme

theorem encoded_bit (p : ParsedSig) (i : Nat) (hi : i<B) :
    (encodeSig p).getLsbD i=sigBit p i :=
  getLsbD_bitVecOfFn _ _ _ hi

theorem honest_fields (p : ParsedSig) (ctr : Nat) (hc : ctr<M_FTS)
    (hfield : p.ctrFts=BitVec.ofNat 32 ctr) : Domain (encodeSig p) := by
  apply (domain_iff _).mpr
  constructor
  · exact (encoded_bit p P (by decide)).trans (by rfl)
  · intro i hlo hhi
    change 28664<i at hlo; change i<28664+8 at hhi
    refine (encoded_bit p i (by change i<28792; omega)).trans ?_
    have ha : ¬i<128 := by omega
    have hb : ¬i<8*OFF_HI := by change ¬i<8*3552; omega
    have hd : ¬i<8*OFF_HI+TOTAL_NODES := by change ¬i<8*3552+221; omega
    have he : ¬i<8*OFF_CTR_FTS := by change ¬i<8*3580; omega
    have hf : i<8*OFF_CTR_HT := by change i<8*3584; omega
    simp only [sigBit,ha,hb,hd,he,hf,if_true,if_false,hfield]
    have hj : 25≤i-8*OFF_CTR_FTS := by change 25≤i-8*3580; omega
    change ctr<20000000 at hc
    have hpow : 2^25≤2^(i-8*OFF_CTR_FTS) := Nat.pow_le_pow_right (by decide) hj
    have hbound : ctr<2^(i-8*OFF_CTR_FTS) := Nat.lt_of_lt_of_le (Nat.lt_trans hc (by decide : 20000000<2^25)) hpow
    change (BitVec.ofNat 32 ctr).getLsbD (i-8*OFF_CTR_FTS) = false
    rw [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow hbound, Bool.and_false]

theorem honest_field_roundtrip (p : ParsedSig) (ctr : Nat) (hc : ctr<M_FTS)
    (hfield : p.ctrFts=BitVec.ofNat 32 ctr) : expand (pack (encodeSig p))=encodeSig p :=
  expand_pack _ (honest_fields p ctr hc hfield)

end ShrincsGolfCandidate.WctCompact
