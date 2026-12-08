import ShrincsGolfCandidate.F5_2871.OccReplay0
import ShrincsGolfCandidate.F5_2871.OccReplay1
import ShrincsGolfCandidate.F5_2871.OccReplay2
import ShrincsGolfCandidate.F5_2871.OccReplay3
import ShrincsGolfCandidate.F5_2871.OccReplay4
import ShrincsGolfCandidate.F5_2871.OccReplay5
import ShrincsGolfCandidate.F5_2871.OccReplay6
import ShrincsGolfCandidate.F5_2871.OccReplay7
import ShrincsGolfCandidate.F5_2871.OccReplay8
import ShrincsGolfCandidate.F5_2871.OccReplay9
import ShrincsGolfCandidate.F5_2871.OccReplay10
import ShrincsGolfCandidate.F5_2871.OccReplay11

namespace ShrincsGolfCandidate.F5_2871.OccReplay
open ShrincsGolfCandidate.F5_2871.OccNumeric
open ShrincsGolfCandidate.F5_2871.OccDP

theorem f5_inside_eq {q : Nat} (hq : q ≤ Q_CUT) : f5Inside q = f5Predicted q := by
  have hq' : q ≤ 67 := hq
  interval_cases q
  · exact OccReplay0.replay_0
  · exact OccReplay0.replay_1
  · exact OccReplay0.replay_2
  · exact OccReplay0.replay_3
  · exact OccReplay0.replay_4
  · exact OccReplay0.replay_5
  · exact OccReplay0.replay_6
  · exact OccReplay0.replay_7
  · exact OccReplay0.replay_8
  · exact OccReplay0.replay_9
  · exact OccReplay0.replay_10
  · exact OccReplay0.replay_11
  · exact OccReplay0.replay_12
  · exact OccReplay0.replay_13
  · exact OccReplay0.replay_14
  · exact OccReplay0.replay_15
  · exact OccReplay0.replay_16
  · exact OccReplay0.replay_17
  · exact OccReplay0.replay_18
  · exact OccReplay0.replay_19
  · exact OccReplay0.replay_20
  · exact OccReplay0.replay_21
  · exact OccReplay0.replay_22
  · exact OccReplay0.replay_23
  · exact OccReplay0.replay_24
  · exact OccReplay0.replay_25
  · exact OccReplay0.replay_26
  · exact OccReplay0.replay_27
  · exact OccReplay0.replay_28
  · exact OccReplay0.replay_29
  · exact OccReplay0.replay_30
  · exact OccReplay0.replay_31
  · exact OccReplay1.replay_32
  · exact OccReplay1.replay_33
  · exact OccReplay1.replay_34
  · exact OccReplay1.replay_35
  · exact OccReplay1.replay_36
  · exact OccReplay1.replay_37
  · exact OccReplay1.replay_38
  · exact OccReplay1.replay_39
  · exact OccReplay1.replay_40
  · exact OccReplay2.replay_41
  · exact OccReplay2.replay_42
  · exact OccReplay2.replay_43
  · exact OccReplay2.replay_44
  · exact OccReplay2.replay_45
  · exact OccReplay2.replay_46
  · exact OccReplay3.replay_47
  · exact OccReplay3.replay_48
  · exact OccReplay3.replay_49
  · exact OccReplay3.replay_50
  · exact OccReplay4.replay_51
  · exact OccReplay4.replay_52
  · exact OccReplay4.replay_53
  · exact OccReplay5.replay_54
  · exact OccReplay5.replay_55
  · exact OccReplay5.replay_56
  · exact OccReplay6.replay_57
  · exact OccReplay6.replay_58
  · exact OccReplay7.replay_59
  · exact OccReplay7.replay_60
  · exact OccReplay8.replay_61
  · exact OccReplay8.replay_62
  · exact OccReplay9.replay_63
  · exact OccReplay9.replay_64
  · exact OccReplay10.replay_65
  · exact OccReplay10.replay_66
  · exact OccReplay11.replay_67

theorem f5_lower6_le {q : Nat} (hq : q ≤ Q_CUT) (pick : Nat → Nat) (hp : ∀ z ≤ q, pick z ≤ z) :
    round (sum (q + 1) fun z => read (bins 16 q) q z * read (f5State5 q) z (pick z)) ≤ f5PredLo6 q := by
  have hq' : q ≤ 67 := hq
  interval_cases q
  · exact OccReplay0.lower6_0 pick hp
  · exact OccReplay0.lower6_1 pick hp
  · exact OccReplay0.lower6_2 pick hp
  · exact OccReplay0.lower6_3 pick hp
  · exact OccReplay0.lower6_4 pick hp
  · exact OccReplay0.lower6_5 pick hp
  · exact OccReplay0.lower6_6 pick hp
  · exact OccReplay0.lower6_7 pick hp
  · exact OccReplay0.lower6_8 pick hp
  · exact OccReplay0.lower6_9 pick hp
  · exact OccReplay0.lower6_10 pick hp
  · exact OccReplay0.lower6_11 pick hp
  · exact OccReplay0.lower6_12 pick hp
  · exact OccReplay0.lower6_13 pick hp
  · exact OccReplay0.lower6_14 pick hp
  · exact OccReplay0.lower6_15 pick hp
  · exact OccReplay0.lower6_16 pick hp
  · exact OccReplay0.lower6_17 pick hp
  · exact OccReplay0.lower6_18 pick hp
  · exact OccReplay0.lower6_19 pick hp
  · exact OccReplay0.lower6_20 pick hp
  · exact OccReplay0.lower6_21 pick hp
  · exact OccReplay0.lower6_22 pick hp
  · exact OccReplay0.lower6_23 pick hp
  · exact OccReplay0.lower6_24 pick hp
  · exact OccReplay0.lower6_25 pick hp
  · exact OccReplay0.lower6_26 pick hp
  · exact OccReplay0.lower6_27 pick hp
  · exact OccReplay0.lower6_28 pick hp
  · exact OccReplay0.lower6_29 pick hp
  · exact OccReplay0.lower6_30 pick hp
  · exact OccReplay0.lower6_31 pick hp
  · exact OccReplay1.lower6_32 pick hp
  · exact OccReplay1.lower6_33 pick hp
  · exact OccReplay1.lower6_34 pick hp
  · exact OccReplay1.lower6_35 pick hp
  · exact OccReplay1.lower6_36 pick hp
  · exact OccReplay1.lower6_37 pick hp
  · exact OccReplay1.lower6_38 pick hp
  · exact OccReplay1.lower6_39 pick hp
  · exact OccReplay1.lower6_40 pick hp
  · exact OccReplay2.lower6_41 pick hp
  · exact OccReplay2.lower6_42 pick hp
  · exact OccReplay2.lower6_43 pick hp
  · exact OccReplay2.lower6_44 pick hp
  · exact OccReplay2.lower6_45 pick hp
  · exact OccReplay2.lower6_46 pick hp
  · exact OccReplay3.lower6_47 pick hp
  · exact OccReplay3.lower6_48 pick hp
  · exact OccReplay3.lower6_49 pick hp
  · exact OccReplay3.lower6_50 pick hp
  · exact OccReplay4.lower6_51 pick hp
  · exact OccReplay4.lower6_52 pick hp
  · exact OccReplay4.lower6_53 pick hp
  · exact OccReplay5.lower6_54 pick hp
  · exact OccReplay5.lower6_55 pick hp
  · exact OccReplay5.lower6_56 pick hp
  · exact OccReplay6.lower6_57 pick hp
  · exact OccReplay6.lower6_58 pick hp
  · exact OccReplay7.lower6_59 pick hp
  · exact OccReplay7.lower6_60 pick hp
  · exact OccReplay8.lower6_61 pick hp
  · exact OccReplay8.lower6_62 pick hp
  · exact OccReplay9.lower6_63 pick hp
  · exact OccReplay9.lower6_64 pick hp
  · exact OccReplay10.lower6_65 pick hp
  · exact OccReplay10.lower6_66 pick hp
  · exact OccReplay11.lower6_67 pick hp

theorem f5_upper6_eq {q : Nat} (hlo : 16 ≤ q) (hhi : q ≤ Q_CUT) : f5InUpper6 q = f5PredUp6 q := by
  have hhi' : q ≤ 67 := hhi
  interval_cases q
  · exact OccReplay0.upper6_16
  · exact OccReplay0.upper6_17
  · exact OccReplay0.upper6_18
  · exact OccReplay0.upper6_19
  · exact OccReplay0.upper6_20
  · exact OccReplay0.upper6_21
  · exact OccReplay0.upper6_22
  · exact OccReplay0.upper6_23
  · exact OccReplay0.upper6_24
  · exact OccReplay0.upper6_25
  · exact OccReplay0.upper6_26
  · exact OccReplay0.upper6_27
  · exact OccReplay0.upper6_28
  · exact OccReplay0.upper6_29
  · exact OccReplay0.upper6_30
  · exact OccReplay0.upper6_31
  · exact OccReplay1.upper6_32
  · exact OccReplay1.upper6_33
  · exact OccReplay1.upper6_34
  · exact OccReplay1.upper6_35
  · exact OccReplay1.upper6_36
  · exact OccReplay1.upper6_37
  · exact OccReplay1.upper6_38
  · exact OccReplay1.upper6_39
  · exact OccReplay1.upper6_40
  · exact OccReplay2.upper6_41
  · exact OccReplay2.upper6_42
  · exact OccReplay2.upper6_43
  · exact OccReplay2.upper6_44
  · exact OccReplay2.upper6_45
  · exact OccReplay2.upper6_46
  · exact OccReplay3.upper6_47
  · exact OccReplay3.upper6_48
  · exact OccReplay3.upper6_49
  · exact OccReplay3.upper6_50
  · exact OccReplay4.upper6_51
  · exact OccReplay4.upper6_52
  · exact OccReplay4.upper6_53
  · exact OccReplay5.upper6_54
  · exact OccReplay5.upper6_55
  · exact OccReplay5.upper6_56
  · exact OccReplay6.upper6_57
  · exact OccReplay6.upper6_58
  · exact OccReplay7.upper6_59
  · exact OccReplay7.upper6_60
  · exact OccReplay8.upper6_61
  · exact OccReplay8.upper6_62
  · exact OccReplay9.upper6_63
  · exact OccReplay9.upper6_64
  · exact OccReplay10.upper6_65
  · exact OccReplay10.upper6_66
  · exact OccReplay11.upper6_67

end ShrincsGolfCandidate.F5_2871.OccReplay
