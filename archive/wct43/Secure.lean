import ShrincsGolfCandidate.CounterRank.Rank
import ShrincsGolfCandidate.CounterRank.PublicGame
import ShrincsGolfCandidate.Wct5.Security.BlindBound

namespace ShrincsGolfCandidate.CounterRank
open ShrincsGolf ShrincsGolfCandidate.Wct5.Scheme ShrincsGolfCandidate.Wct5.Security.FiniteTable
noncomputable instance actualCodec43 : Protocol.Codec43 where
  put := pack
  get := expand
  inverse := packed_iff

theorem actual_game43 (p : Programs Protocol.big) (a : Adversary Protocol.small) :
    game (Protocol.rankedOf43 p) a = game p (Protocol.reduce43 World a) :=
  Protocol.same_official43 p a

theorem actual_secure43 : IdealSecure (Protocol.rankedOf43 idealProgram) :=
  Protocol.secure_of_full43 idealProgram ShrincsGolfCandidate.Wct5.Security.BlindBound.ideal_secure

end ShrincsGolfCandidate.CounterRank
