import Init
import Init.Omega
namespace ShrincsGolfCandidate.Enum15.Full.UpperPad
set_option maxRecDepth 8192
def splitAt (a b : Nat) (v : BitVec (a+b)) : BitVec a × BitVec b :=
  (v.extractLsb' b a,v.extractLsb' 0 b)
theorem split_join {a b : Nat} (x : BitVec a) (y : BitVec b) : splitAt a b (x++y)=(x,y) := by
  simp only [splitAt,BitVec.extractLsb'_append_eq_left,BitVec.extractLsb'_append_eq_right]
theorem join_split (a b : Nat) (x : BitVec (a+b)) :
    (splitAt a b x).1 ++ (splitAt a b x).2=x := BitVec.extractLsb'_append_extractLsb'

abbrev Short := BitVec 23096
abbrev Long := BitVec 23104
def embed (s : Short) : Long :=
  let (hi,lo):=splitAt 83 23013 s
  (0#1) ++ (hi ++ ((0#7) ++ lo))
def compact (w : Long) : Option Short := do
  let (p,rest):=splitAt 1 23103 w
  let (hi,raw):=splitAt 83 23020 rest
  let (known,lo):=splitAt 7 23013 raw
  if p=0 ∧ known=0 then some (hi++lo) else none

theorem compact_embed (s : Short) : compact (embed s)=some s := by
  unfold embed compact
  simp only [split_join,join_split];rfl

theorem embed_compact (w : Long) (s : Short) (h : compact w=some s) : embed s=w := by
  rcases e1:splitAt 1 23103 w with ⟨pad,rest⟩
  rcases e2:splitAt 83 23020 rest with ⟨hi,raw⟩
  rcases e3:splitAt 7 23013 raw with ⟨known,lo⟩
  have v1:=join_split 1 23103 w;rw [e1] at v1
  have v2:=join_split 83 23020 rest;rw [e2] at v2
  have v3:=join_split 7 23013 raw;rw [e3] at v3
  simp only [compact,e1,e2,e3] at h
  split at h
  next hp =>
    obtain ⟨hp,hk⟩:=hp
    cases Option.some.inj h
    simp only [embed,split_join];rw [←v1,←v2,←v3,hp,hk];rfl
  next => contradiction

theorem charge_limits : 23103-106+16=23013 ∧ 23013+7+83+1=23104 ∧
    23013+83=8*2887 ∧ 200*2887=577400 ∧ 4121*2887/5024=2368 ∧ 2367≤2368 := by decide

def phy (i : Nat) := if i<224 then i else i+32
theorem dense_side {i : Nat} (h : i<416) :
    phy i<512 ∧ (phy i<256 ↔ i<224) ∧ (phy i<224 ∨ 256≤phy i ∧ phy i<448) := by
  unfold phy;split <;> omega

theorem phy_inj {i j : Nat} (e : phy i=phy j) : i=j := by
  unfold phy at e;split at e <;> split at e <;> omega

theorem relay_disjoint : (5,7)≠(6,7) ∧ (3,5)≠(3,6) ∧ (1,6)≠(1,7) := by decide
theorem work_schedule (left right : Nat) (ok : Bool) :
    416*941+411+4*left+3*right+(if ok then 1 else 0)=
    391867+4*left+3*right+(if ok then 1 else 0) := rfl

/-- Fixed low seven-bit slice inside #370's 106-bit transmitted raw field. -/
def answerWord (hi : BitVec 233) (v : BitVec 7) (lo : BitVec 16) : BitVec 256 := hi ++ (v ++ lo)
def answerSplit (a : BitVec 256) :=
  let (h,l):=splitAt 233 23 a
  let (v,t):=splitAt 7 16 l
  (h,v,t)
theorem answer_parts (hi : BitVec 233) (v : BitVec 7) (lo : BitVec 16) :
    answerSplit (answerWord hi v lo)=(hi,v,lo) := by simp only [answerSplit,answerWord,split_join]
theorem parts_answer (a : BitVec 256) :
    answerWord (answerSplit a).1 (answerSplit a).2.1 (answerSplit a).2.2=a := by
  simp only [answerWord,answerSplit,join_split]
/-- Explicit bijection: any specified value has precisely 2^249 raw oracle answers. -/
def sliceFibre (v : BitVec 7) := {a : BitVec 256 // (answerSplit a).2.1=v}
def toFibre (v : BitVec 7) (p : BitVec 233 × BitVec 16) : sliceFibre v :=
  ⟨answerWord p.1 v p.2,by rw [answer_parts]⟩
def fromFibre (v : BitVec 7) (a : sliceFibre v) := ((answerSplit a.val).1,(answerSplit a.val).2.2)
theorem slice_left (v : BitVec 7) (p : BitVec 233 × BitVec 16) : fromFibre v (toFibre v p)=p := by
  simp only [fromFibre,toFibre,answer_parts]
theorem slice_right (v : BitVec 7) (p : sliceFibre v) : toFibre v (fromFibre v p)=p := by
  rcases p with ⟨a,ha⟩;apply Subtype.ext
  change answerWord (answerSplit a).1 v (answerSplit a).2.2=a
  rw [←ha];exact parts_answer a
end ShrincsGolfCandidate.Enum15.Full.UpperPad
