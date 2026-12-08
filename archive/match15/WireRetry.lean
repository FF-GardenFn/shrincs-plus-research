import ShrincsGolfCandidate.Enum15.Full.UpperPad.PadRetry
namespace ShrincsGolfCandidate.Enum15.Full.Match15
open ShrincsGolfCandidate.Enum15.Full.UpperPad (Scl zUp upperZ)
open ShrincsGolfCandidate.Enum15.Full.Root20 (rat_upper enc_sound Encl bits20 bitExp)
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

abbrev MatchShort := BitVec 23088
abbrev MatchLong := BitVec 23104

/-- Encode the sibling field recovered from the other child. A different label
usually expands the same short string to a different parent string. -/
def expandMatch (label : BitVec 15) (s : MatchShort) : MatchLong :=
  let (hi,lo) := UpperPad.splitAt 75 23013 s
  (0#1) ++ (hi ++ (label ++ lo))

def compactMatch (label : BitVec 15) (w : MatchLong) : Option MatchShort := do
  let (pad,rest) := UpperPad.splitAt 1 23103 w
  let (hi,raw) := UpperPad.splitAt 75 23028 rest
  let (field,lo) := UpperPad.splitAt 15 23013 raw
  if pad=0 ∧ field=label then some (hi++lo) else none

theorem compact_expand (label : BitVec 15) (s : MatchShort) :
    compactMatch label (expandMatch label s)=some s := by
  unfold expandMatch compactMatch
  simp only [UpperPad.split_join,UpperPad.join_split];rfl

theorem expand_compact (label : BitVec 15) (w : MatchLong) (s : MatchShort)
    (h : compactMatch label w=some s) : expandMatch label s=w := by
  rcases e1:UpperPad.splitAt 1 23103 w with ⟨pad,rest⟩
  rcases e2:UpperPad.splitAt 75 23028 rest with ⟨hi,raw⟩
  rcases e3:UpperPad.splitAt 15 23013 raw with ⟨v,lo⟩
  have v1:=UpperPad.join_split 1 23103 w;rw [e1] at v1
  have v2:=UpperPad.join_split 75 23028 rest;rw [e2] at v2
  have v3:=UpperPad.join_split 15 23013 raw;rw [e3] at v3
  simp only [compactMatch,e1,e2,e3] at h
  split at h
  next hp =>
    obtain ⟨hp,hk⟩:=hp
    cases Option.some.inj h
    simp only [expandMatch,UpperPad.split_join];rw [←v1,←v2,←v3,hp,hk];rfl
  next => contradiction

theorem wrong_label (a b : BitVec 15) (s : MatchShort) (h : a≠b) :
    compactMatch b (expandMatch a s)=none := by
  unfold compactMatch expandMatch
  simp only [UpperPad.split_join]
  exact if_neg (fun hp => h hp.2)

theorem wire_resources :
    23103-106+16=23013 ∧ 23013+15+75+1=23104 ∧ 23013+75=8*2886 ∧
    200*2886=577200 ∧ 4121*2886/5024=2367 := by decide

/-- The low 15-bit slice is inside the 120 low raw bits preserved by Merkle
reduction. On a fresh 256-bit answer its label fibre has size 2^241. -/
def labelSplit (a : BitVec 256) :=
  let (hi,low) := UpperPad.splitAt 225 31 a
  let (lab,lo) := UpperPad.splitAt 15 16 low
  (hi,lab,lo)

def labelJoin (hi : BitVec 225) (lab : BitVec 15) (lo : BitVec 16) : BitVec 256 :=
  hi ++ (lab ++ lo)

theorem label_split_join (hi : BitVec 225) (lab : BitVec 15) (lo : BitVec 16) :
    labelSplit (labelJoin hi lab lo)=(hi,lab,lo) := by simp only [labelSplit,labelJoin,UpperPad.split_join]
theorem label_join_split (x : BitVec 256) :
    labelJoin (labelSplit x).1 (labelSplit x).2.1 (labelSplit x).2.2=x := by
  simp only [labelJoin,labelSplit,UpperPad.join_split]

def labelFibre (lab : BitVec 15) := {x : BitVec 256 // (labelSplit x).2.1=lab}
def toLabel (lab : BitVec 15) (p : BitVec 225 × BitVec 16) : labelFibre lab :=
  ⟨labelJoin p.1 lab p.2,by rw [label_split_join]⟩
def fromLabel (lab : BitVec 15) (v : labelFibre lab) := ((labelSplit v.val).1,(labelSplit v.val).2.2)

theorem label_left (lab : BitVec 15) (p : BitVec 225 × BitVec 16) : fromLabel lab (toLabel lab p)=p := by
  simp only [fromLabel,toLabel,label_split_join]
theorem label_right (lab : BitVec 15) (p : labelFibre lab) : toLabel lab (fromLabel lab p)=p := by
  rcases p with ⟨x,h⟩;apply Subtype.ext
  change labelJoin (labelSplit x).1 lab (labelSplit x).2.2=x
  rw [←h];exact label_join_split x

/-- Cleared probabilities: fresh last frame times fraction of eligible labels.
The hypotheses about per-history fresh frames remain separate from this arithmetic. -/
theorem left_hazard (t : Nat) (ht : t<1024) :
    127*32768*2^127 ≤ 128*(32768-159)*(2^127-3*t) := by omega
theorem right_hazard (t : Nat) (ht : t<32768) :
    32768*2^127 ≤ 208*160*(2^127-2*t) := by omega

/-- 159 or fewer distinct labels means at least 865 failed additions. The
crude union over at most 2^1024 possible subsets is already sufficient. -/
theorem left_tail_price : 1024-159=865 ∧ 2^1024*2^5031 = (128 : Nat)^865 := by decide +kernel

abbrev TS : Nat := 2^350
theorem right_tail_price : (207 : Nat)^32768*2^227 ≤ 208^32768 := by
  have h:=rat_upper (s:=208*TS) (a:=207*TS) (R:=32768) (num:=1) (den:=2^227)
    (by decide) (bits20 16 32768) (by decide +kernel) (by decide +kernel)
  simp only [Nat.one_mul,Nat.mul_pow] at h
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (by decide : 0<TS) (n:=32768))
  calc
    207^32768*2^227*TS^32768 = (207^32768*TS^32768)*2^227 := Nat.mul_right_comm _ _ _
    _ ≤ 208^32768*TS^32768 := h

theorem joint_failure_room :
    227≤5031 ∧ 2*2^(364-227)+4+2^(364-150)+2^(364-129) < 2^(364-128) := by decide +kernel

theorem successful_charge (l r : Nat) :
    416*941 + 411 + 4*l + 3*r + 4 + 1 = 391872 + 4*l + 3*r := by omega

theorem fixed_cost_enclosure : zUp^391872*Scl ≤ upperZ 391872*Scl^391872 := by
  have helper (n : Nat) (e : bitExp (bits20 20 n)=n) :
      zUp^n*Scl ≤ upperZ n*Scl^n := by
    have h:=enc_sound (s:=Scl) (by decide) zUp (bits20 20 n)
    unfold Encl at h; rw [e] at h;exact h
  exact helper 391872 (by decide +kernel)

/-- Under the two stated per-history hazards: stage factors are
(127 z^4/(128-z^4))^160 and z^3/(208-207 z^3). No independent-trials premise. -/
theorem keygen_envelope :
    upperZ 4 < 128*Scl ∧ 207*upperZ 3 < 208*Scl ∧
    upperZ 391872*(127*upperZ 4)^160*upperZ 3 <
      61793*Scl*(128*Scl-upperZ 4)^160*(208*Scl-207*upperZ 3) ∧
    61793<65536 := by decide +kernel

end ShrincsGolfCandidate.Enum15.Full.Match15
