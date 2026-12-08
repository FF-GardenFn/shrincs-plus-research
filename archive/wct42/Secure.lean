import ShrincsGolfCandidate.CounterRank.Rank
import ShrincsGolfCandidate.CounterRank.PublicGame
import ShrincsGolfCandidate.Wct5.Security.BlindBound

namespace ShrincsGolfCandidate.CounterRank
open ShrincsGolf ShrincsGolfCandidate.Wct5.Scheme ShrincsGolfCandidate.Wct5.Security.FiniteTable
noncomputable instance actualCodec42 : Protocol.Codec42 where
  put := pack
  get := expand
  inverse := packed_iff

theorem actual_game42 (p : Programs Protocol.big) (a : Adversary Protocol.small) :
    game (Protocol.rankedOf42 p) a = game p (Protocol.reduce42 World a) :=
  Protocol.same_official42 p a

theorem actual_secure42 : IdealSecure (Protocol.rankedOf42 idealProgram) :=
  Protocol.secure_of_full42 idealProgram ShrincsGolfCandidate.Wct5.Security.BlindBound.ideal_secure

end ShrincsGolfCandidate.CounterRank
