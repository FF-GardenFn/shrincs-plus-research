import ShrincsGolfCandidate.WctCompact.Wire

namespace ShrincsGolfCandidate.WctCompact
abbrev U8 := BitVec 8
def byteAt {n : Nat} (x : BitVec n) (j : Nat) : U8 := x.extractLsb' (8*j) 8

def keep (a : U8) := (a.setWidth 64).setWidth 8
def cleared (a : U8) := (a.setWidth 64 &&& 223#64).setWidth 8
def highCounter (a : U8) := (((a.setWidth 64 >>> 5) &&& 1#64).setWidth 8)
def packedPad (a b : U8) :=
  (((a.setWidth 64 &&& 223#64) ||| ((b.setWidth 64 &&& 1#64) <<< 5)).setWidth 8)

theorem keep_id (a : U8) : keep a=a := by simp [keep]
theorem byte_bit {n : Nat} (x : BitVec n) (j i : Nat) (h : i<8) :
    (byteAt x j).getLsbD i=x.getLsbD (8*j+i) := by
  simp only [byteAt,BitVec.getLsbD_extractLsb',h,decide_true,Bool.true_and]

theorem packedPad_bit (a b : U8) (i : Nat) (hi : i<8) :
    (packedPad a b).getLsbD i=(if i=5 then b.getLsbD 0 else a.getLsbD i) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    simp only [packedPad,BitVec.getLsbD_setWidth,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft]
    simp
  | _+8 => omega

theorem cleared_bit (a : U8) (i : Nat) (hi : i<8) :
    (cleared a).getLsbD i=(if i=5 then false else a.getLsbD i) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    simp only [cleared,BitVec.getLsbD_setWidth,BitVec.getLsbD_and]
    simp
  | _+8 => omega

theorem highCounter_bit (a : U8) (i : Nat) (hi : i<8) :
    (highCounter a).getLsbD i=(if i=0 then a.getLsbD 5 else false) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    simp only [highCounter,BitVec.getLsbD_setWidth,BitVec.getLsbD_and,BitVec.getLsbD_ushiftRight]
    simp
  | _+8 => omega

def packByte (b : Nat → U8) (j : Nat) : U8 :=
  if j=3579 then packedPad (b 3579) (b 3583) else if j=3583 then keep (b 3598) else b j
def expandByte (b : Nat → U8) (j : Nat) : U8 :=
  if j=3579 then cleared (b 3579) else if j=3583 then highCounter (b 3579) else if j=3598 then keep (b 3583) else b j

theorem pack_byte (y : BitVec B) (j : Nat) (hj : j<3598) :
    byteAt (pack y) j=packByte (byteAt y) j := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [byte_bit _ _ _ hi,pack,at_build _ (by change 8*j+i<28784; omega)]
  by_cases ha : j=3579
  · subst j; rw [packByte,if_pos rfl,packedPad_bit _ _ _ hi]
    by_cases h : i=5
    · subst i; rw [if_pos rfl,byte_bit _ _ _ (by decide)]; rfl
    · rw [if_neg h,byte_bit _ _ _ hi]
      congr 1
      simp only [e,P,T,N]; repeat' split
      all_goals omega
  · by_cases hb : j=3583
    · subst j; rw [packByte,if_neg (by decide),if_pos rfl,keep_id,byte_bit _ _ _ hi]
      congr 1
      simp only [e,P,T,N]; repeat' split
      all_goals omega
    · rw [packByte,if_neg ha,if_neg hb,byte_bit _ _ _ hi]
      congr 1
      simp only [e,P,T,N]; repeat' split
      all_goals omega

theorem expand_byte (x : BitVec N) (j : Nat) (hj : j<3599) :
    byteAt (expand x) j=expandByte (byteAt x) j := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [byte_bit _ _ _ hi,expand,at_build _ (by change 8*j+i<28792; omega)]
  by_cases ha : j=3579
  · subst j; rw [expandByte,if_pos rfl,cleared_bit _ _ hi]
    by_cases h : i=5
    · subst i; rw [if_pos rfl]; exact BitVec.getLsbD_of_ge _ _ (by decide)
    · rw [if_neg h,byte_bit _ _ _ hi]
      congr 1
      simp only [d,P,T,N]; repeat' split
      all_goals omega
  · by_cases hb : j=3583
    · subst j; rw [expandByte,if_neg (by decide),if_pos rfl,highCounter_bit _ _ hi]
      by_cases h : i=0
      · subst i; rw [if_pos rfl,byte_bit _ _ _ (by decide)]; rfl
      · rw [if_neg h]
        apply BitVec.getLsbD_of_ge
        simp only [d,P,T,N]; repeat' split
        all_goals omega
    · by_cases hc : j=3598
      · subst j; rw [expandByte,if_neg (by decide),if_neg (by decide),if_pos rfl,keep_id,byte_bit _ _ _ hi]
        congr 1
        simp only [d,P,T,N]; repeat' split
        all_goals omega
      · rw [expandByte,if_neg ha,if_neg hb,if_neg hc,byte_bit _ _ _ hi]
        congr 1
        simp only [d,P,T,N]; repeat' split
        all_goals omega

end ShrincsGolfCandidate.WctCompact
