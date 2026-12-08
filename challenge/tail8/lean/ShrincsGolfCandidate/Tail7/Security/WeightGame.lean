import ShrincsGolfCandidate.Tail7.Security.Weight
import ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.Trim

/-!
# Tail7 security: the weighted games (the lead's interface file)

The interface between the `Static` side (Tail7's experiment reduced to the parent's trimmed game) and the
`WChain` side (the parent's chain with the weight). Nobody else edits this file.

* `fparGame c`: sample a key, recompute the weight honestly. `Pr[= true | (simulateQ shared (fparGame c)).run' ∅]`
  is `Pr[Fpar c]` for the uniform oracle.
* `gameTrimmedW programs Q adv c`: the parent's trimmed game followed by the same recomputation on the same
  oracle; `true` iff the adversary wins and the weight holds. The trimmed game has no call counter, so the
  appended queries cost nothing.

The target the two sides meet at (`WPT`), for `idealProgram`, every `adv`, `1 ≤ Q ≤ 2 ^ 127`, `c < SEARCH_CAP`:

  Pr[= true | (simulateQ shared (gameTrimmedW idealProgram Q adv c)).run' ∅] ≤
    (Q / 2 ^ 127) * Pr[= true | (simulateQ shared (fparGame c)).run' ∅]
-/

namespace ShrincsGolfCandidate.Tail7.Security

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
open ShrincsGolfCandidate.Tail7

/-- Sample a key and recompute the weight honestly. -/
def fparGame (c : Nat) : OracleComp World Bool := do
  let sk ← liftM ($ᵗ SecretKey : ProbComp SecretKey)
  liftM (fparM c (skSeedOf sk))

/-- The parent's trimmed game with the weight: win and `Fpar c` on the same oracle and key. -/
def gameTrimmedW (programs : Programs bgs4Sizes) (Q : Nat) (adv : Adversary bgs4Sizes) (c : Nat) :
    OracleComp World Bool := do
  let sk ← liftM ($ᵗ SecretKey : ProbComp SecretKey)
  let win ← gameTrimmedWithSk programs Q adv sk
  let w ← liftM (fparM c (skSeedOf sk))
  pure (win && w)

end ShrincsGolfCandidate.Tail7.Security
